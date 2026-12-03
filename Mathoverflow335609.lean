module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis

/-!
# Counterexamples to a homological characterisation of representation-directed algebras

We resolve MathOverflow question 335609 (posed by Mare on July 6, 2019) in the negative,
including its strengthened representation-finite form and its strictly triangular
(acyclic-quiver) variant, over every field `K : Type u` in every universe `u`.

1. **Infinite cyclic Nakayama family** (`exists_nakayama_counterexample_family`): for every
   field `K : Type u` and every integer `m >= 2`, the bound quiver algebra `A_m(K)` of the
   oriented `2m`-cycle modulo `a_{2r+1} a_{2r} = 0` (Kupisch series `[2, 3, ..., 2, 3]`) is
   connected, of `K`-dimension `5m`, and representation-finite with exactly `5m` isomorphism
   classes of indecomposable left modules (including all a priori infinite-dimensional ones);
   every indecomposable module has scalar endomorphisms, vanishing `Ext^i(M, M)` for all `i > 0`,
   and projective dimension at most `2`, yet `ind(A_m(K))` contains a cycle of length `m` of
   nonzero non-isomorphisms (and a short cycle of length `2` when `m = 2`, `dim_K A_2(K) = 10`).

2. **Strictly triangular gentle counterexample** (`exists_triangular_counterexample`): for every
   field `K : Type u`, the `11`-dimensional gentle algebra `B(K)` on `5` vertices with arrows
   `a : 0 -> 1`, `b : 1 -> 2`, `c : 2 -> 3`, `d : 3 -> 4`, `e : 0 -> 4` modulo `b a = d c = 0`
   is connected, strictly triangular with respect to `5` primitive orthogonal idempotents, and
   representation-finite with exactly `14` isomorphism classes of indecomposable left modules
   (again without assuming finite-dimensionality a priori); every indecomposable module has
   scalar endomorphisms, vanishing `Ext^i(M, M)` for all `i > 0`, and projective dimension at
   most `2`, yet `ind(B(K))` admits a short cycle of length `2` of nonzero non-isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits

universe u

/-! ## Section 1. Linear-algebraic, categorical, and homological preliminaries -/

/-- Every nonzero vector in a vector space over a field admits a dual functional taking value `1`.
-/
private lemma exists_dual_eq_one {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {w : V} (hw : w ≠ 0) : ∃ φ : V →ₗ[K] K, φ w = 1 := by
  let S : Submodule K V := Submodule.span K ({w} : Set V)
  obtain ⟨C, hC⟩ := S.exists_isCompl
  have huniq : ∀ x : S, ∀ c₁ c₂ : K, c₁ • w = (x : V) → c₂ • w = (x : V) → c₁ = c₂ := by
    intro x c₁ c₂ h₁ h₂
    have hsub : (c₁ - c₂) • w = 0 := by rw [sub_smul, h₁, h₂, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw)
  have hex : ∀ x : S, ∃ c : K, c • w = (x : V) := fun x => Submodule.mem_span_singleton.mp x.2
  let coord : S →ₗ[K] K :=
    { toFun := fun x => Classical.choose (hex x)
      map_add' := fun x y => huniq (x + y) _ (Classical.choose (hex x) + Classical.choose (hex y))
        (Classical.choose_spec (hex (x + y)))
        (by rw [add_smul, Classical.choose_spec (hex x), Classical.choose_spec (hex y)]; rfl)
      map_smul' := fun r x => huniq (r • x) _ (r * Classical.choose (hex x))
        (Classical.choose_spec (hex (r • x)))
        (by rw [mul_smul, Classical.choose_spec (hex x)]; rfl) }
  refine ⟨coord.comp (S.projectionOnto C hC), ?_⟩
  have hwS : w ∈ S := Submodule.subset_span (Set.mem_singleton w)
  change coord (S.projectionOnto C hC (⟨w, hwS⟩ : S)) = 1
  rw [Submodule.projectionOnto_apply_left]
  exact huniq ⟨w, hwS⟩ _ 1 (Classical.choose_spec (hex ⟨w, hwS⟩)) (one_smul K w)

/-- A vector outside a subspace `S` admits a functional equal to `1` on it and `0` on `S`. -/
private lemma exists_dual_eq_one_vanishing {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) {y : V} (hy : y ∉ S) :
    ∃ φ : V →ₗ[K] K, φ y = 1 ∧ ∀ s ∈ S, φ s = 0 := by
  have hne : S.mkQ y ≠ 0 := by
    intro h
    exact hy ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := V ⧸ S) hne
  refine ⟨ψ.comp S.mkQ, hψ, fun s hs => ?_⟩
  change ψ (S.mkQ s) = 0
  rw [show S.mkQ s = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hs, map_zero]

/-- If `ker f <= ker g` for `K`-linear maps into `V` and `K`, then `g` factors through `f`. -/
private lemma exists_linear_factor {K U V : Type u} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (g : U →ₗ[K] K)
    (hfg : ∀ u : U, f u = 0 → g u = 0) :
    ∃ π : V →ₗ[K] K, ∀ u : U, π (f u) = g u := by
  let R : Submodule K V := LinearMap.range f
  obtain ⟨C, hC⟩ := R.exists_isCompl
  have hex : ∀ y : R, ∃ u : U, f u = (y : V) := fun y => y.2
  have hwd : ∀ u₁ u₂ : U, f u₁ = f u₂ → g u₁ = g u₂ := fun u₁ u₂ h =>
    sub_eq_zero.mp (by rw [← map_sub]; exact hfg (u₁ - u₂) (by rw [map_sub, h, sub_self]))
  let onR : R →ₗ[K] K :=
    { toFun := fun y => g (Classical.choose (hex y))
      map_add' := fun y₁ y₂ => by
        rw [← map_add]
        exact hwd _ _ (by
          rw [map_add, Classical.choose_spec (hex (y₁ + y₂)),
            Classical.choose_spec (hex y₁), Classical.choose_spec (hex y₂)]
          rfl)
      map_smul' := fun c y => by
        change g (Classical.choose (hex (c • y))) = c • g (Classical.choose (hex y))
        rw [← map_smul]
        exact hwd _ _ (by
          rw [map_smul, Classical.choose_spec (hex (c • y)), Classical.choose_spec (hex y)]
          rfl) }
  refine ⟨onR.comp (R.projectionOnto C hC), fun u => ?_⟩
  have hfu : f u ∈ R := ⟨u, rfl⟩
  change onR (R.projectionOnto C hC (⟨f u, hfu⟩ : R)) = g u
  rw [Submodule.projectionOnto_apply_left]
  exact hwd _ u (Classical.choose_spec (hex ⟨f u, hfu⟩))

/-- Canonical `K`-vector space wrapper around a left `A`-module `M` via `algebraMap K A`. -/
private structure KView (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : Type u where
  val : M

private instance kViewAddCommGroup (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : AddCommGroup (KView K M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg KView.mk (add_assoc _ _ _)
  zero_add _ := congrArg KView.mk (zero_add _)
  add_zero _ := congrArg KView.mk (add_zero _)
  add_comm _ _ := congrArg KView.mk (add_comm _ _)
  neg_add_cancel _ := congrArg KView.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg KView.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg KView.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg KView.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg KView.mk (zero_zsmul _)
  zsmul_succ' n _ := congrArg KView.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg KView.mk (SubNegMonoid.zsmul_neg' n _)

private instance kViewModule (K : Type u) {A : Type u} [Field K] [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : Module K (KView K M) where
  smul c x := ⟨algebraMap K A c • x.val⟩
  one_smul x := congrArg KView.mk (by rw [map_one, one_smul])
  mul_smul a b x := congrArg KView.mk (by
    change algebraMap K A (a * b) • x.val = algebraMap K A a • (algebraMap K A b • x.val)
    rw [map_mul, mul_smul])
  smul_zero c := congrArg KView.mk (smul_zero (algebraMap K A c))
  smul_add c x y := congrArg KView.mk (smul_add (algebraMap K A c) x.val y.val)
  add_smul a b x := congrArg KView.mk (by
    change algebraMap K A (a + b) • x.val = algebraMap K A a • x.val + algebraMap K A b • x.val
    rw [map_add, add_smul])
  zero_smul x := congrArg KView.mk (by rw [map_zero, zero_smul])

private lemma kView_zero {K A : Type u} [Field K] [Ring A] [Algebra K A] {M : ModuleCat.{u} A} :
    (⟨0⟩ : KView K M) = 0 := rfl

private lemma kView_add {K A : Type u} [Field K] [Ring A] [Algebra K A] {M : ModuleCat.{u} A}
    (x y : M) : (⟨x + y⟩ : KView K M) = ⟨x⟩ + ⟨y⟩ := rfl

private lemma kView_smul {K A : Type u} [Field K] [Ring A] [Algebra K A] {M : ModuleCat.{u} A}
    (c : K) (x : M) : (⟨algebraMap K A c • x⟩ : KView K M) = c • ⟨x⟩ := rfl

/-- Restricting scalars from a `K`-algebra `A` preserves finite `K`-spanning sets. -/
private lemma finite_restrictScalars_of_fg {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {V : Type u} [AddCommGroup V] [Module A V] {d : ℕ} (gen : Fin d → V)
    (hgen : ∀ v : V, ∃ c : Fin d → K, v = ∑ i : Fin d, algebraMap K A (c i) • gen i) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj (ModuleCat.of A V)) := by
  let W : ModuleCat.{u} K := (ModuleCat.restrictScalars (algebraMap K A)).obj (ModuleCat.of A V)
  let F : (Fin d → K) →ₗ[K] W :=
    { toFun := fun c => ∑ i : Fin d, algebraMap K A (c i) • gen i
      map_add' := fun c₁ c₂ => by
        have h1 : (∑ i : Fin d, algebraMap K A (c₁ i) • (gen i : V)) +
            (∑ i : Fin d, algebraMap K A (c₂ i) • (gen i : V)) =
            ∑ i : Fin d, algebraMap K A (c₁ i + c₂ i) • (gen i : V) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [map_add, add_smul]
        exact h1.symm
      map_smul' := fun r c => by
        have h1 : ∀ s : Finset (Fin d),
            algebraMap K A r • (∑ i ∈ s, algebraMap K A (c i) • (gen i : V)) =
              ∑ i ∈ s, algebraMap K A (r * c i) • (gen i : V) := fun s => by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_smul]
        exact (h1 Finset.univ).symm }
  refine Module.Finite.of_surjective F fun v => ?_
  obtain ⟨c, hc⟩ := hgen v
  exact ⟨c, hc.symm⟩

/-- A `K`-algebra equipped with an explicit `Fin d`-indexed `K`-spanning/independent map has
`finrank K A = d` and is finite over `K`. -/
private lemma finrank_of_linearEquiv_pi {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {ι : Type} [Fintype ι] (e : A ≃ₗ[K] (ι → K)) :
    Module.finrank K A = Fintype.card ι ∧ Module.Finite K A :=
  ⟨by rw [e.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun K ι)],
    Module.Finite.equiv e.symm⟩

/-- A nontrivial module is not a zero object in `ModuleCat`. -/
private lemma not_isZero_of_nontrivial {A : Type u} [Ring A] (V : Type u)
    [AddCommGroup V] [Module A V] [Nontrivial V] : ¬ IsZero (ModuleCat.of A V) := by
  intro hz
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hid : (𝟙 (ModuleCat.of A V) : ModuleCat.of A V ⟶ ModuleCat.of A V) = 0 :=
    hz.eq_of_src _ _
  have hv0 : v = 0 := congrArg (fun f : ModuleCat.of A V ⟶ ModuleCat.of A V => f v) hid
  exact hv hv0

/-- A nonzero retract of an indecomposable module is isomorphic to that module. -/
private lemma iso_of_retract_of_indecomposable {A : Type u} [Ring A]
    {M : ModuleCat.{u} A} (hM : Indecomposable M)
    {N : Type u} [AddCommGroup N] [Module A N] [Nontrivial N]
    (ι : N →ₗ[A] M) (π : M →ₗ[A] N) (hπι : ∀ y : N, π (ι y) = y) :
    Nonempty (M ≅ ModuleCat.of A N) := by
  let K0 := LinearMap.ker π
  let q : M →ₗ[A] K0 :=
    { toFun := fun x => ⟨x - ι (π x), by
        change π (x - ι (π x)) = 0
        rw [map_sub, hπι, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by
        change (x + y) - ι (π (x + y)) = (x - ι (π x)) + (y - ι (π y))
        rw [map_add, map_add]
        abel)
      map_smul' := fun a x => Subtype.ext (by
        change a • x - ι (π (a • x)) = a • (x - ι (π x))
        rw [map_smul, map_smul, smul_sub]) }
  let toBip : M ⟶ ModuleCat.of A N ⊞ ModuleCat.of A K0 :=
    biprod.lift (ModuleCat.ofHom π) (ModuleCat.ofHom q)
  let fromBip : ModuleCat.of A N ⊞ ModuleCat.of A K0 ⟶ M :=
    biprod.desc (ModuleCat.ofHom ι) (ModuleCat.ofHom K0.subtype)
  have h1 : toBip ≫ fromBip = 𝟙 M := by
    ext x
    simp only [toBip, fromBip, biprod.lift_desc, ModuleCat.hom_comp, ModuleCat.hom_add,
      ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Submodule.subtype_apply]
    change ι (π x) + (x - ι (π x)) = x
    abel
  have h2 : fromBip ≫ toBip = 𝟙 (ModuleCat.of A N ⊞ ModuleCat.of A K0) := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [toBip, fromBip, Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
        Category.comp_id, biprod.inl_fst]
        exact ModuleCat.hom_ext (LinearMap.ext fun y => hπι y)
      · simp only [toBip, fromBip, Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
        Category.comp_id, biprod.inl_snd]
        exact ModuleCat.hom_ext (LinearMap.ext fun y =>
          Subtype.ext (by change ι y - ι (π (ι y)) = 0; rw [hπι, sub_self]))
    · apply biprod.hom_ext
      · simp only [toBip, fromBip, Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
        Category.comp_id, biprod.inr_fst]
        exact ModuleCat.hom_ext (LinearMap.ext fun z => z.2)
      · simp only [toBip, fromBip, Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
        Category.comp_id, biprod.inr_snd]
        exact ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (by
          change (z : M) - ι (π (z : M)) = (z : M)
          rw [show π (z : M) = 0 from z.2, map_zero, sub_zero]))
  have hK0 : IsZero (ModuleCat.of A K0) :=
    (hM.2 _ _ ⟨toBip, fromBip, h1, h2⟩).resolve_left (not_isZero_of_nontrivial N)
  refine ⟨⟨ModuleCat.ofHom π, ModuleCat.ofHom ι, ?_, ?_⟩⟩
  · ext x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id,
      LinearMap.comp_apply, LinearMap.id_apply]
    have hz : q x = 0 := by
      have hid : (𝟙 (ModuleCat.of A K0) : ModuleCat.of A K0 ⟶ ModuleCat.of A K0) = 0 :=
        hK0.eq_of_src _ _
      exact congrArg (fun f : ModuleCat.of A K0 ⟶ ModuleCat.of A K0 => f (q x)) hid
    exact (sub_eq_zero.mp (congrArg Subtype.val hz)).symm
  · ext y
    exact hπι y

/-- Any nontrivial module over a `K`-algebra whose endomorphisms are all `K`-scalars is
indecomposable. -/
private lemma indecomposable_of_scalar_end {K A : Type u} [Field K] [Ring A] [Algebra K A]
    (V : Type u) [AddCommGroup V] [Module A V] [Nontrivial V]
    (hEnd : ∀ f : ModuleCat.of A V ⟶ ModuleCat.of A V,
      ∃ c : K, ∀ v : V, f v = algebraMap K A c • v) :
    Indecomposable (ModuleCat.of A V) := by
  refine ⟨not_isZero_of_nontrivial V, fun Y Z e => ?_⟩
  let p : ModuleCat.of A V ⟶ ModuleCat.of A V := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
  obtain ⟨c, hc⟩ := hEnd p
  have hpp : p ≫ p = p := by
    simp only [p, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst_assoc]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hcc : c * c = c := by
    have h1 : (p ≫ p) v₀ = p v₀ := congrArg (fun f : ModuleCat.of A V ⟶ _ => f v₀) hpp
    change p (p v₀) = p v₀ at h1
    rw [hc (p v₀), hc v₀, ← mul_smul, ← map_mul] at h1
    have h2 : algebraMap K A (c * c - c) • v₀ = 0 := by
      rw [map_sub, sub_smul, h1, sub_self]
    by_contra hne
    have hinv : c * c - c ≠ 0 := sub_ne_zero.mpr hne
    have hv : v₀ = 0 := by
      calc v₀ = (1 : A) • v₀ := (one_smul A v₀).symm
        _ = algebraMap K A ((c * c - c)⁻¹ * (c * c - c)) • v₀ := by
            rw [inv_mul_cancel₀ hinv, map_one]
        _ = algebraMap K A (c * c - c)⁻¹ • (algebraMap K A (c * c - c) • v₀) := by
            rw [map_mul, mul_smul]
        _ = 0 := by rw [h2, smul_zero]
    exact hv₀ hv
  rcases mul_eq_zero.mp (show (c - 1) * c = 0 by rw [sub_mul, one_mul, sub_eq_zero]; exact hcc)
    with hc1 | hc0
  · right
    have hc' : c = 1 := sub_eq_zero.mp hc1
    have hp1 : p = 𝟙 (ModuleCat.of A V) := by
      ext v
      change p v = v
      rw [hc v, hc', map_one, one_smul]
    have hidZ : 𝟙 Z = 0 := by
      calc 𝟙 Z = biprod.inr ≫ biprod.snd := biprod.inr_snd.symm
        _ = biprod.inr ≫ e.inv ≫ 𝟙 (ModuleCat.of A V) ≫ e.hom ≫ biprod.snd := by
            rw [Category.id_comp, e.inv_hom_id_assoc]
        _ = biprod.inr ≫ e.inv ≫ p ≫ e.hom ≫ biprod.snd := by rw [hp1]
        _ = 0 := by
            simp only [p, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd, comp_zero]
    exact IsZero.of_iso (by rw [IsZero.iff_id_eq_zero]; exact hidZ) (Iso.refl Z)
  · left
    have hp0 : p = 0 := by
      ext v
      change p v = 0
      rw [hc v, hc0, map_zero, zero_smul]
    have hidY : 𝟙 Y = 0 := by
      have h1 : (biprod.inl : Y ⟶ Y ⊞ Z) ≫ e.inv ≫ p ≫ e.hom ≫ biprod.fst = 𝟙 Y := by
        simp only [p, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst_assoc, biprod.inl_fst]
      rw [hp0, zero_comp, comp_zero, comp_zero] at h1
      exact h1.symm
    exact IsZero.of_iso (by rw [IsZero.iff_id_eq_zero]; exact hidY) (Iso.refl Y)

/-- Scalar endomorphism property and higher `Ext` vanishing transfer across module isomorphisms. -/
private lemma scalar_end_of_iso {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {M N : ModuleCat.{u} A} (e : M ≅ N)
    (hEnd : ∀ g : N ⟶ N, ∃ c : K, ∀ w : N, g w = algebraMap K A c • w) :
    ∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = algebraMap K A c • v := by
  intro f
  obtain ⟨c, hc⟩ := hEnd (e.inv ≫ f ≫ e.hom)
  refine ⟨c, fun v => ?_⟩
  have h1 : e.hom (f v) = algebraMap K A c • e.hom v := by
    have h2 := hc (e.hom v)
    have h3 : (e.inv ≫ f ≫ e.hom) (e.hom v) = e.hom (f v) := by
      change e.hom (f (e.inv (e.hom v))) = e.hom (f v)
      have hiv : e.inv (e.hom v) = v :=
        congrArg (fun q : M ⟶ M => q v) e.hom_inv_id
      rw [hiv]
    exact h3.symm.trans h2
  have h4 : e.inv (e.hom (f v)) = e.inv (algebraMap K A c • e.hom v) := congrArg e.inv h1
  rw [map_smul] at h4
  have hiv1 : e.inv (e.hom (f v)) = f v := congrArg (fun q : M ⟶ M => q (f v)) e.hom_inv_id
  have hiv2 : e.inv (e.hom v) = v := congrArg (fun q : M ⟶ M => q v) e.hom_inv_id
  rw [hiv1, hiv2] at h4
  exact h4

private lemma finite_of_iso {K A : Type u} [Field K] [Ring A] [Algebra K A]
    {M N : ModuleCat.{u} A} (e : M ≅ N)
    (hN : Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj N)) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj M) := by
  let eK := (ModuleCat.restrictScalars (algebraMap K A)).mapIso e
  refine Module.Finite.of_surjective eK.inv.hom fun v => ⟨eK.hom v, ?_⟩
  exact congrArg (fun q : ((ModuleCat.restrictScalars (algebraMap K A)).obj M) ⟶ _ => q v)
    eK.hom_inv_id

private lemma subsingleton_ext_of_iso_left {A : Type u} [Ring A]
    {M N : ModuleCat.{u} A} (e : M ≅ N) (Y : ModuleCat.{u} A) (i : ℕ)
    (h : Subsingleton (Abelian.Ext N Y i)) :
    Subsingleton (Abelian.Ext M Y i) := by
  refine ⟨fun x₁ x₂ => ?_⟩
  have heq : (Abelian.Ext.mk₀ e.inv).comp x₁ (zero_add i) =
      (Abelian.Ext.mk₀ e.inv).comp x₂ (zero_add i) := h.elim _ _
  have h1 := congrArg (fun z => (Abelian.Ext.mk₀ e.hom).comp z (zero_add i)) heq
  simpa only [Abelian.Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id,
    Abelian.Ext.mk₀_id_comp] using h1

private lemma subsingleton_ext_of_iso {A : Type u} [Ring A]
    {M N : ModuleCat.{u} A} (e : M ≅ N) (i : ℕ)
    (h : Subsingleton (Abelian.Ext N N i)) :
    Subsingleton (Abelian.Ext M M i) := by
  have hNY : Subsingleton (Abelian.Ext N M i) := by
    refine ⟨fun x₁ x₂ => ?_⟩
    have heq : x₁.comp (Abelian.Ext.mk₀ e.hom) (add_zero i) =
        x₂.comp (Abelian.Ext.mk₀ e.hom) (add_zero i) := h.elim _ _
    have h1 := congrArg (fun z => z.comp (Abelian.Ext.mk₀ e.inv) (add_zero i)) heq
    simpa only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Abelian.Ext.comp_mk₀_id] using h1
  exact subsingleton_ext_of_iso_left e M i hNY

/-- The free left `A`-module of rank `1` is projective in `ModuleCat.{u} A`. -/
private lemma projective_self (A : Type u) [Ring A] : Projective (ModuleCat.of A A) := by
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective e).mp he (f (1 : A))
  let g : A →ₗ[A] E :=
    { toFun := fun a => a • u
      map_add' := fun a b => add_smul a b u
      map_smul' := fun a b => mul_smul a b u }
  refine ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext fun a => ?_)⟩
  change e (a • u) = f a
  rw [map_smul, hu, ← map_smul, smul_eq_mul, mul_one]

/-- Any retract of the regular left module `A` is projective in `ModuleCat.{u} A`. -/
private lemma projective_of_retract_self {A : Type u} [Ring A]
    {P : Type u} [AddCommGroup P] [Module A P]
    (ι : P →ₗ[A] A) (π : A →ₗ[A] P) (hπι : ∀ p : P, π (ι p) = p) :
    Projective (ModuleCat.of A P) := by
  have hA : Projective (ModuleCat.of A A) := projective_self A
  refine ⟨fun {E X} f e he => ?_⟩
  let h := @Projective.factorThru _ _ _ _ _ hA (ModuleCat.ofHom π ≫ f) e he
  refine ⟨ModuleCat.ofHom ι ≫ h, ?_⟩
  have hcomp : h ≫ e = ModuleCat.ofHom π ≫ f :=
    @Projective.factorThru_comp _ _ _ _ _ hA (ModuleCat.ofHom π ≫ f) e he
  rw [Category.assoc, hcomp, ← Category.assoc]
  have hid : ModuleCat.ofHom ι ≫ ModuleCat.ofHom π = 𝟙 (ModuleCat.of A P) := by
    ext p; exact hπι p
  rw [hid, Category.id_comp]

/-- A binary product of projective modules is projective. -/
private lemma projective_prod {A : Type u} [Ring A]
    {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (hP : Projective (ModuleCat.of A P)) (hQ : Projective (ModuleCat.of A Q)) :
    Projective (ModuleCat.of A (P × Q)) := by
  refine ⟨fun {E X} f e he => ?_⟩
  let inl : ModuleCat.of A P ⟶ ModuleCat.of A (P × Q) := ModuleCat.ofHom (LinearMap.inl A P Q)
  let inr : ModuleCat.of A Q ⟶ ModuleCat.of A (P × Q) := ModuleCat.ofHom (LinearMap.inr A P Q)
  let fst : ModuleCat.of A (P × Q) ⟶ ModuleCat.of A P := ModuleCat.ofHom (LinearMap.fst A P Q)
  let snd : ModuleCat.of A (P × Q) ⟶ ModuleCat.of A Q := ModuleCat.ofHom (LinearMap.snd A P Q)
  let gP := @Projective.factorThru _ _ _ _ _ hP (inl ≫ f) e he
  let gQ := @Projective.factorThru _ _ _ _ _ hQ (inr ≫ f) e he
  have hPc : gP ≫ e = inl ≫ f := @Projective.factorThru_comp _ _ _ _ _ hP (inl ≫ f) e he
  have hQc : gQ ≫ e = inr ≫ f := @Projective.factorThru_comp _ _ _ _ _ hQ (inr ≫ f) e he
  refine ⟨fst ≫ gP + snd ≫ gQ, ?_⟩
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, hPc, hQc,
    ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp]
  have hid : fst ≫ inl + snd ≫ inr = 𝟙 (ModuleCat.of A (P × Q)) := by
    exact ModuleCat.hom_ext (LinearMap.ext fun pq => Prod.ext (by simp [fst, snd, inl,
      inr]) (by simp [fst, snd, inl, inr]))
  rw [hid, Category.id_comp]

/-- Short exact sequence builder in `ModuleCat.{u} A`. -/
private lemma mk_shortExact {A : Type u} [Ring A]
    {L P M : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (f : L →ₗ[A] P) (g : P →ₗ[A] M)
    (hcomp : ∀ x : L, g (f x) = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hexact : ∀ p : P, g p = 0 → ∃ x : L, f x = p) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by ext x; exact hcomp x)).ShortExact :=
  { exact := (ShortComplex.moduleCat_exact_iff _).mpr hexact
    mono_f := (ModuleCat.mono_iff_injective _).mpr hinj
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hsurj }

/-- Contravariant `Ext^1` vanishing from a projective presentation `0 -> L -> P -> M -> 0`
in which every morphism `L -> Y` extends along `f : L -> P`. -/
private lemma subsingleton_ext_one_of_ses {A : Type u} [Ring A]
    {L P M Y : Type u} [AddCommGroup L] [Module A L] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] [AddCommGroup Y] [Module A Y]
    (hP : Projective (ModuleCat.of A P))
    (f : L →ₗ[A] P) (g : P →ₗ[A] M) (hcomp : ∀ x : L, g (f x) = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hexact : ∀ p : P, g p = 0 → ∃ x : L, f x = p)
    (hlift : ∀ φ : L →ₗ[A] Y, ∃ ψ : P →ₗ[A] Y, ∀ x : L, ψ (f x) = φ x) :
    Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A Y) 1) := by
  have hS := mk_shortExact f g hcomp hinj hsurj hexact
  refine subsingleton_of_forall_eq 0 fun x₃ => ?_
  have hz : (Abelian.Ext.mk₀ (ModuleCat.ofHom g)).comp x₃ (zero_add 1) = 0 :=
    @Abelian.Ext.eq_zero_of_projective _ _ _ _ _ _ 0 hP _
  obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS (ModuleCat.of A Y) x₃
    hz (add_zero 1)
  let φ := Abelian.Ext.homEquiv₀ x₁
  obtain ⟨ψ, hψ⟩ := hlift φ.hom
  have hfac : φ = ModuleCat.ofHom f ≫ ModuleCat.ofHom ψ := by
    ext x; exact (hψ x).symm
  have hx₁ : x₁ = (Abelian.Ext.mk₀ (ModuleCat.ofHom f)).comp
      (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ)) (zero_add 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, ← hfac, Abelian.Ext.mk₀_homEquiv₀_apply]
  rw [hx₁]
  exact hS.extClass_comp_assoc (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ))

/-- Contravariant dimension-shifting: if `0 -> L -> P -> M -> 0` is short exact with `P`
projective, then `Ext^n(L, Y) = 0` (`n >= 1`) implies `Ext^{n+1}(M, Y) = 0`. -/
private lemma subsingleton_ext_succ_of_ses {A : Type u} [Ring A]
    {L P M : Type u} [AddCommGroup L] [Module A L] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (Y : ModuleCat.{u} A)
    (hP : Projective (ModuleCat.of A P))
    (f : L →ₗ[A] P) (g : P →ₗ[A] M) (hcomp : ∀ x : L, g (f x) = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hexact : ∀ p : P, g p = 0 → ∃ x : L, f x = p)
    (k : ℕ) (hL : Subsingleton (Abelian.Ext (ModuleCat.of A L) Y (k + 1))) :
    Subsingleton (Abelian.Ext (ModuleCat.of A M) Y (k + 2)) := by
  have hS := mk_shortExact f g hcomp hinj hsurj hexact
  refine subsingleton_of_forall_eq 0 fun x₃ => ?_
  have hz : (Abelian.Ext.mk₀ (ModuleCat.ofHom g)).comp x₃ (zero_add (k + 2)) = 0 :=
    @Abelian.Ext.eq_zero_of_projective _ _ _ _ _ _ (k + 1) hP _
  obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hz (Nat.one_add (k + 1))
  rw [hL.elim x₁ 0, Abelian.Ext.comp_zero]

/-- Complete `Ext^{>0}(M, Y) = 0` from a length-`1` projective resolution `0 -> P1 -> P0 -> M -> 0`
with the morphism extension property into `Y`. -/
private lemma ext_vanish_pdim_one {A : Type u} [Ring A]
    {P1 P0 M Y : Type u} [AddCommGroup P1] [Module A P1] [AddCommGroup P0] [Module A P0]
    [AddCommGroup M] [Module A M] [AddCommGroup Y] [Module A Y]
    (hP1 : Projective (ModuleCat.of A P1)) (hP0 : Projective (ModuleCat.of A P0))
    (f : P1 →ₗ[A] P0) (g : P0 →ₗ[A] M) (hcomp : ∀ x, g (f x) = 0)
    (hinj : Function.Injective f) (hsurj : Function.Surjective g)
    (hexact : ∀ p, g p = 0 → ∃ x, f x = p)
    (hlift : ∀ φ : P1 →ₗ[A] Y, ∃ ψ : P0 →ₗ[A] Y, ∀ x, ψ (f x) = φ x) :
    ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A Y) i) := by
  intro i hi
  match i with
  | 1 => exact subsingleton_ext_one_of_ses hP0 f g hcomp hinj hsurj hexact hlift
  | k + 2 =>
    exact subsingleton_ext_succ_of_ses (ModuleCat.of A Y) hP0 f g hcomp hinj hsurj hexact k
      (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ (ModuleCat.of A Y) hP1 k)

/-- A module morphism with a nonzero kernel element is not an isomorphism. -/
private lemma not_isIso_of_ker_ne_zero {A : Type u} [Ring A] {M N : ModuleCat.{u} A}
    (f : M ⟶ N) {x : M} (hx : x ≠ 0) (hfx : f x = 0) : ¬ IsIso f := by
  intro hiso
  have h1 : (f ≫ inv f) x = x := congrArg (fun q : M ⟶ M => q x) (IsIso.hom_inv_id f)
  change (inv f) (f x) = x at h1
  rw [hfx, map_zero] at h1
  exact hx h1.symm

/-! ## Section 2. The cyclic Nakayama counterexample family `A_m(K)` (`m >= 2`) -/

/-- Cyclic successor on `Fin m`. -/
private def fnext {m : ℕ} (r : Fin m) : Fin m :=
  ⟨(r.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩

/-- Cyclic predecessor on `Fin m`. -/
private def fprev {m : ℕ} (r : Fin m) : Fin m :=
  ⟨(r.1 + m - 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt r.2)⟩

private lemma fnext_fprev {m : ℕ} (r : Fin m) : fnext (fprev r) = r := by
  apply Fin.ext
  have hm : 0 < m := Nat.zero_lt_of_lt r.2
  by_cases hr : r.1 = 0
  · simp only [fnext, fprev, hr, zero_add]
    have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · simp only [fnext, fprev]
    have h1 : r.1 + m - 1 = m + (r.1 - 1) := by omega
    have hlt : r.1 - 1 < m := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt,
      show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]

private lemma fnext_ne_self {m : ℕ} (hm : 2 ≤ m) (r : Fin m) : fnext r ≠ r := by
  intro h
  have hv : (r.1 + 1) % m = r.1 := congrArg Fin.val h
  by_cases hlt : r.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : r.1 + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv; omega

/-- The `5m`-dimensional cyclic Nakayama `K`-algebra `A_m(K)` with Kupisch series
`[2, 3, ..., 2, 3]` on `2m` vertices: even idempotents `e0 r`, odd idempotents `e1 r`,
even-to-odd arrows `a0 r : e0 r -> e1 r`, odd-to-even arrows `a1 r : e1 r -> e0 (r+1)`,
and length-`2` paths `p r = a0 (r+1) * a1 r : e1 r -> e1 (r+1)`, with `a1 r * a0 r = 0`. -/
private structure NakAlg (K : Type u) (m : ℕ) : Type u where
  e0 : Fin m → K
  e1 : Fin m → K
  a0 : Fin m → K
  a1 : Fin m → K
  p : Fin m → K

private lemma NakAlg.ext {K : Type u} {m : ℕ} {x y : NakAlg K m}
    (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1) (h2 : x.a0 = y.a0)
    (h3 : x.a1 = y.a1) (h4 : x.p = y.p) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

private instance nakAlgRing (K : Type u) [Field K] (m : ℕ) : Ring (NakAlg K m) where
  zero := ⟨0, 0, 0, 0, 0⟩
  one := ⟨fun _ => 1, fun _ => 1, 0, 0, 0⟩
  add x y := ⟨x.e0 + y.e0, x.e1 + y.e1, x.a0 + y.a0, x.a1 + y.a1, x.p + y.p⟩
  neg x := ⟨-x.e0, -x.e1, -x.a0, -x.a1, -x.p⟩
  sub x y := ⟨x.e0 - y.e0, x.e1 - y.e1, x.a0 - y.a0, x.a1 - y.a1, x.p - y.p⟩
  nsmul n x := ⟨n • x.e0, n • x.e1, n • x.a0, n • x.a1, n • x.p⟩
  zsmul n x := ⟨n • x.e0, n • x.e1, n • x.a0, n • x.a1, n • x.p⟩
  natCast n := ⟨fun _ => n, fun _ => n, 0, 0, 0⟩
  intCast n := ⟨fun _ => n, fun _ => n, 0, 0, 0⟩
  mul x y :=
    { e0 := fun r => x.e0 r * y.e0 r
      e1 := fun r => x.e1 r * y.e1 r
      a0 := fun r => x.e1 r * y.a0 r + x.a0 r * y.e0 r
      a1 := fun r => x.e0 (fnext r) * y.a1 r + x.a1 r * y.e1 r
      p := fun r => x.e1 (fnext r) * y.p r + x.a0 (fnext r) * y.a1 r + x.p r * y.e1 r }
  add_assoc x y z := by apply NakAlg.ext <;> funext r <;> exact add_assoc _ _ _
  zero_add x := by apply NakAlg.ext <;> funext r <;> exact zero_add _
  add_zero x := by apply NakAlg.ext <;> funext r <;> exact add_zero _
  add_comm x y := by apply NakAlg.ext <;> funext r <;> exact add_comm _ _
  neg_add_cancel x := by apply NakAlg.ext <;> funext r <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by apply NakAlg.ext <;> funext r <;> exact sub_eq_add_neg _ _
  nsmul_zero x := by apply NakAlg.ext <;> funext r <;> exact zero_nsmul _
  nsmul_succ n x := by apply NakAlg.ext <;> funext r <;> exact succ_nsmul _ _
  zsmul_zero' x := by apply NakAlg.ext <;> funext r <;> exact zero_zsmul _
  zsmul_succ' n x := by apply NakAlg.ext <;> funext r <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by apply NakAlg.ext <;> funext r <;> exact SubNegMonoid.zsmul_neg' n _
  natCast_zero := by apply NakAlg.ext <;> funext r <;> first | exact Nat.cast_zero | rfl
  natCast_succ n := by
    apply NakAlg.ext <;> funext r <;> first | exact Nat.cast_succ n | exact (add_zero 0).symm
  intCast_ofNat n := by apply NakAlg.ext <;> funext r <;> first | exact Int.cast_natCast n | rfl
  intCast_negSucc n := by
    apply NakAlg.ext <;> funext r <;> first | exact Int.cast_negSucc n | exact neg_zero.symm
  mul_assoc x y z := by
    apply NakAlg.ext <;> funext r
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
    · change (x.e1 r * y.e1 r) * z.a0 r + (x.e1 r * y.a0 r + x.a0 r * y.e0 r) * z.e0 r =
        x.e1 r * (y.e1 r * z.a0 r + y.a0 r * z.e0 r) + x.a0 r * (y.e0 r * z.e0 r)
      ring
    · change (x.e0 (fnext r) * y.e0 (fnext r)) * z.a1 r +
          (x.e0 (fnext r) * y.a1 r + x.a1 r * y.e1 r) * z.e1 r =
        x.e0 (fnext r) * (y.e0 (fnext r) * z.a1 r + y.a1 r * z.e1 r) +
          x.a1 r * (y.e1 r * z.e1 r)
      ring
    · change (x.e1 (fnext r) * y.e1 (fnext r)) * z.p r +
          (x.e1 (fnext r) * y.a0 (fnext r) + x.a0 (fnext r) * y.e0 (fnext r)) * z.a1 r +
          (x.e1 (fnext r) * y.p r + x.a0 (fnext r) * y.a1 r + x.p r * y.e1 r) * z.e1 r =
        x.e1 (fnext r) * (y.e1 (fnext r) * z.p r + y.a0 (fnext r) * z.a1 r + y.p r * z.e1 r) +
          x.a0 (fnext r) * (y.e0 (fnext r) * z.a1 r + y.a1 r * z.e1 r) +
          x.p r * (y.e1 r * z.e1 r)
      ring
  one_mul x := by
    apply NakAlg.ext <;> funext r
    · exact one_mul _
    · exact one_mul _
    · change 1 * x.a0 r + 0 * x.e0 r = x.a0 r; ring
    · change 1 * x.a1 r + 0 * x.e1 r = x.a1 r; ring
    · change 1 * x.p r + 0 * x.a1 r + 0 * x.e1 r = x.p r; ring
  mul_one x := by
    apply NakAlg.ext <;> funext r
    · exact mul_one _
    · exact mul_one _
    · change x.e1 r * 0 + x.a0 r * 1 = x.a0 r; ring
    · change x.e0 (fnext r) * 0 + x.a1 r * 1 = x.a1 r; ring
    · change x.e1 (fnext r) * 0 + x.a0 (fnext r) * 0 + x.p r * 1 = x.p r; ring
  left_distrib x y z := by
    apply NakAlg.ext <;> funext r
    · exact mul_add _ _ _
    · exact mul_add _ _ _
    · change x.e1 r * (y.a0 r + z.a0 r) + x.a0 r * (y.e0 r + z.e0 r) =
        (x.e1 r * y.a0 r + x.a0 r * y.e0 r) + (x.e1 r * z.a0 r + x.a0 r * z.e0 r); ring
    · change x.e0 (fnext r) * (y.a1 r + z.a1 r) + x.a1 r * (y.e1 r + z.e1 r) =
        (x.e0 (fnext r) * y.a1 r + x.a1 r * y.e1 r) +
          (x.e0 (fnext r) * z.a1 r + x.a1 r * z.e1 r); ring
    · change x.e1 (fnext r) * (y.p r + z.p r) + x.a0 (fnext r) * (y.a1 r + z.a1 r) +
          x.p r * (y.e1 r + z.e1 r) =
        (x.e1 (fnext r) * y.p r + x.a0 (fnext r) * y.a1 r + x.p r * y.e1 r) +
          (x.e1 (fnext r) * z.p r + x.a0 (fnext r) * z.a1 r + x.p r * z.e1 r); ring
  right_distrib x y z := by
    apply NakAlg.ext <;> funext r
    · exact add_mul _ _ _
    · exact add_mul _ _ _
    · change (x.e1 r + y.e1 r) * z.a0 r + (x.a0 r + y.a0 r) * z.e0 r =
        (x.e1 r * z.a0 r + x.a0 r * z.e0 r) + (y.e1 r * z.a0 r + y.a0 r * z.e0 r); ring
    · change (x.e0 (fnext r) + y.e0 (fnext r)) * z.a1 r + (x.a1 r + y.a1 r) * z.e1 r =
        (x.e0 (fnext r) * z.a1 r + x.a1 r * z.e1 r) +
          (y.e0 (fnext r) * z.a1 r + y.a1 r * z.e1 r); ring
    · change (x.e1 (fnext r) + y.e1 (fnext r)) * z.p r +
          (x.a0 (fnext r) + y.a0 (fnext r)) * z.a1 r + (x.p r + y.p r) * z.e1 r =
        (x.e1 (fnext r) * z.p r + x.a0 (fnext r) * z.a1 r + x.p r * z.e1 r) +
          (y.e1 (fnext r) * z.p r + y.a0 (fnext r) * z.a1 r + y.p r * z.e1 r); ring
  zero_mul x := by
    apply NakAlg.ext <;> funext r
    · exact zero_mul _
    · exact zero_mul _
    · change 0 * x.a0 r + 0 * x.e0 r = 0; ring
    · change 0 * x.a1 r + 0 * x.e1 r = 0; ring
    · change 0 * x.p r + 0 * x.a1 r + 0 * x.e1 r = 0; ring
  mul_zero x := by
    apply NakAlg.ext <;> funext r
    · exact mul_zero _
    · exact mul_zero _
    · change x.e1 r * 0 + x.a0 r * 0 = 0; ring
    · change x.e0 (fnext r) * 0 + x.a1 r * 0 = 0; ring
    · change x.e1 (fnext r) * 0 + x.a0 (fnext r) * 0 + x.p r * 0 = 0; ring

private instance nakAlgModuleK (K : Type u) [Field K] (m : ℕ) : Module K (NakAlg K m) where
  smul c x := ⟨c • x.e0, c • x.e1, c • x.a0, c • x.a1, c • x.p⟩
  one_smul _ := by apply NakAlg.ext <;> funext r <;> exact one_mul _
  mul_smul a b _ := by apply NakAlg.ext <;> funext r <;> exact mul_assoc a b _
  smul_add c _ _ := by apply NakAlg.ext <;> funext r <;> exact mul_add c _ _
  smul_zero c := by apply NakAlg.ext <;> funext r <;> exact mul_zero c
  add_smul a b _ := by apply NakAlg.ext <;> funext r <;> exact add_mul a b _
  zero_smul _ := by apply NakAlg.ext <;> funext r <;> exact zero_mul _

private instance nakAlgAlgebra (K : Type u) [Field K] (m : ℕ) : Algebra K (NakAlg K m) :=
  Algebra.ofModule'
    (fun c x => by
      apply NakAlg.ext <;> funext r
      · change (c * 1) * x.e0 r = c * x.e0 r; ring
      · change (c * 1) * x.e1 r = c * x.e1 r; ring
      · change (c * 1) * x.a0 r + (c * 0) * x.e0 r = c * x.a0 r; ring
      · change (c * 1) * x.a1 r + (c * 0) * x.e1 r = c * x.a1 r; ring
      · change (c * 1) * x.p r + (c * 0) * x.a1 r + (c * 0) * x.e1 r = c * x.p r; try ring)
    (fun c x => by
      apply NakAlg.ext <;> funext r
      · change x.e0 r * (c * 1) = c * x.e0 r; ring
      · change x.e1 r * (c * 1) = c * x.e1 r; ring
      · change x.e1 r * (c * 0) + x.a0 r * (c * 1) = c * x.a0 r; ring
      · change x.e0 (fnext r) * (c * 0) + x.a1 r * (c * 1) = c * x.a1 r; ring
      · change x.e1 (fnext r) * (c * 0) + x.a0 (fnext r) * (c * 0) + x.p r * (c * 1) =
          c * x.p r; try ring)

private lemma nakAlg_finrank (K : Type u) [Field K] (m : ℕ) :
    Module.finrank K (NakAlg K m) = 5 * m ∧ Module.Finite K (NakAlg K m) := by
  let e : NakAlg K m ≃ₗ[K] (Fin 5 × Fin m → K) :=
    { toFun := fun x ij => match ij.1 with
        | 0 => x.e0 ij.2
        | 1 => x.e1 ij.2
        | 2 => x.a0 ij.2
        | 3 => x.a1 ij.2
        | 4 => x.p ij.2
      invFun := fun f =>
        ⟨fun r => f (0, r), fun r => f (1, r), fun r => f (2, r),
          fun r => f (3, r), fun r => f (4, r)⟩
      left_inv := fun x => by apply NakAlg.ext <;> funext r <;> rfl
      right_inv := fun f => by
        funext ⟨i, r⟩
        fin_cases i <;> rfl
      map_add' := fun x y => by
        funext ⟨i, r⟩
        fin_cases i <;> rfl
      map_smul' := fun c x => by
        funext ⟨i, r⟩
        fin_cases i <;> rfl }
  have h := finrank_of_linearEquiv_pi e
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Standard path-basis elements of `NakAlg K m`. -/
private def nakDelta {K : Type u} [Field K] {m : ℕ} (r : Fin m) (c : K) : Fin m → K :=
  fun s => if s = r then c else 0

private def nakE0 (K : Type u) [Field K] {m : ℕ} (r : Fin m) : NakAlg K m :=
  ⟨nakDelta r 1, 0, 0, 0, 0⟩

private def nakE1 (K : Type u) [Field K] {m : ℕ} (r : Fin m) : NakAlg K m :=
  ⟨0, nakDelta r 1, 0, 0, 0⟩

private def nakA0 (K : Type u) [Field K] {m : ℕ} (r : Fin m) : NakAlg K m :=
  ⟨0, 0, nakDelta r 1, 0, 0⟩

private def nakA1 (K : Type u) [Field K] {m : ℕ} (r : Fin m) : NakAlg K m :=
  ⟨0, 0, 0, nakDelta r 1, 0⟩

private def nakP (K : Type u) [Field K] {m : ℕ} (r : Fin m) : NakAlg K m :=
  ⟨0, 0, 0, 0, nakDelta r 1⟩

private lemma nak_decomp {K : Type u} [Field K] {m : ℕ} (x : NakAlg K m) :
    x = (∑ r : Fin m, x.e0 r • nakE0 K r) + (∑ r : Fin m, x.e1 r • nakE1 K r) +
      (∑ r : Fin m, x.a0 r • nakA0 K r) + (∑ r : Fin m, x.a1 r • nakA1 K r) +
      (∑ r : Fin m, x.p r • nakP K r) := by
  have hsum : ∀ (f : Fin m → K) (s : Fin m),
      (∑ r : Fin m, f r * nakDelta r (1 : K) s) = f s := fun f s => by
    simp [nakDelta]
  have hzero : ∀ (f : Fin m → K) (s : Fin m),
      (∑ r : Fin m, f r * (0 : K)) = (0 : K) := fun _ _ => by simp
  have hcoord : ∀ (g : NakAlg K m → Fin m → K),
      (∀ a b : NakAlg K m, g (a + b) = g a + g b) →
      (∀ (c : K) (a : NakAlg K m), g (c • a) = c • g a) →
      ∀ (u : Fin m → NakAlg K m) (f : Fin m → K) (s : Fin m),
        g (∑ r : Fin m, f r • u r) s = ∑ r : Fin m, f r * g (u r) s := by
    intro g hadd hsmul u f s
    let φ : NakAlg K m →+ K :=
      { toFun := fun a => g a s
        map_zero' := by
          have := congrFun (hsmul 0 0) s
          simpa using this
        map_add' := fun a b => congrFun (hadd a b) s }
    change φ (∑ r : Fin m, f r • u r) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrFun (hsmul (f r) (u r)) s
  apply NakAlg.ext <;> funext s
  · simp only [show ∀ a b : NakAlg K m, (a + b).e0 = a.e0 + b.e0 from fun _ _ => rfl,
      Pi.add_apply, hcoord NakAlg.e0 (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [nakE0, nakE1, nakA0, nakA1, nakP, hsum]
  · simp only [show ∀ a b : NakAlg K m, (a + b).e1 = a.e1 + b.e1 from fun _ _ => rfl,
      Pi.add_apply, hcoord NakAlg.e1 (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [nakE0, nakE1, nakA0, nakA1, nakP, hsum]
  · simp only [show ∀ a b : NakAlg K m, (a + b).a0 = a.a0 + b.a0 from fun _ _ => rfl,
      Pi.add_apply, hcoord NakAlg.a0 (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [nakE0, nakE1, nakA0, nakA1, nakP, hsum]
  · simp only [show ∀ a b : NakAlg K m, (a + b).a1 = a.a1 + b.a1 from fun _ _ => rfl,
      Pi.add_apply, hcoord NakAlg.a1 (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [nakE0, nakE1, nakA0, nakA1, nakP, hsum]
  · simp only [show ∀ a b : NakAlg K m, (a + b).p = a.p + b.p from fun _ _ => rfl,
      Pi.add_apply, hcoord NakAlg.p (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [nakE0, nakE1, nakA0, nakA1, nakP, hsum]

private lemma nak_one_eq (K : Type u) [Field K] (m : ℕ) :
    (1 : NakAlg K m) = (∑ r : Fin m, nakE0 K r) + (∑ r : Fin m, nakE1 K r) := by
  have h := nak_decomp (1 : NakAlg K m)
  have he0 : ∀ r : Fin m, (1 : NakAlg K m).e0 r = 1 := fun _ => rfl
  have he1 : ∀ r : Fin m, (1 : NakAlg K m).e1 r = 1 := fun _ => rfl
  have ha0 : ∀ r : Fin m, (1 : NakAlg K m).a0 r = 0 := fun _ => rfl
  have ha1 : ∀ r : Fin m, (1 : NakAlg K m).a1 r = 0 := fun _ => rfl
  have hp : ∀ r : Fin m, (1 : NakAlg K m).p r = 0 := fun _ => rfl
  simpa only [he0, he1, ha0, ha1, hp, one_smul, zero_smul, Finset.sum_const_zero, add_zero] using h

private lemma nak_algebraMap_apply (K : Type u) [Field K] {m : ℕ} (c : K) :
    algebraMap K (NakAlg K m) c = ⟨fun _ => c, fun _ => c, 0, 0, 0⟩ := by
  change c • (1 : NakAlg K m) = _
  apply NakAlg.ext <;> funext r <;> first | exact mul_one c | exact mul_zero c

/-- Key path-multiplication identities in `NakAlg K m`. -/
private lemma fprev_fnext {m : ℕ} (r : Fin m) : fprev (fnext r) = r := by
  apply Fin.ext
  have hm : 0 < m := Nat.zero_lt_of_lt r.2
  simp only [fprev, fnext]
  by_cases hlt : r.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt, show r.1 + 1 + m - 1 = m + r.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
  · have hrm : r.1 + 1 = m := by omega
    have hlt2 : m - 1 < m := by omega
    rw [hrm, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hlt2]
    omega

private lemma fnext_injective {m : ℕ} : Function.Injective (fnext (m := m)) := fun a b h => by
  rw [← fprev_fnext a, h, fprev_fnext b]

private lemma nak_mul_def {K : Type u} [Field K] {m : ℕ} (x y : NakAlg K m) :
    x * y = ⟨fun s => x.e0 s * y.e0 s, fun s => x.e1 s * y.e1 s,
      fun s => x.e1 s * y.a0 s + x.a0 s * y.e0 s,
      fun s => x.e0 (fnext s) * y.a1 s + x.a1 s * y.e1 s,
      fun s => x.e1 (fnext s) * y.p s + x.a0 (fnext s) * y.a1 s + x.p s * y.e1 s⟩ := rfl

private lemma nak_add_def {K : Type u} [Field K] {m : ℕ} (x y : NakAlg K m) :
    x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.a0 + y.a0, x.a1 + y.a1, x.p + y.p⟩ := rfl

private lemma nak_smulK_def {K : Type u} [Field K] {m : ℕ} (c : K) (x : NakAlg K m) :
    c • x = ⟨c • x.e0, c • x.e1, c • x.a0, c • x.a1, c • x.p⟩ := rfl

private lemma nak_zero_def {K : Type u} [Field K] {m : ℕ} :
    (0 : NakAlg K m) = ⟨0, 0, 0, 0, 0⟩ := rfl

private lemma nak_mul_rules (K : Type u) [Field K] {m : ℕ} (r : Fin m) :
    nakA0 K r * nakE0 K r = nakA0 K r ∧
    nakE1 K r * nakA0 K r = nakA0 K r ∧
    nakA1 K r * nakE1 K r = nakA1 K r ∧
    nakE0 K (fnext r) * nakA1 K r = nakA1 K r ∧
    nakA0 K (fnext r) * nakA1 K r = nakP K r ∧
    nakP K r * nakE1 K r = nakP K r ∧
    nakE1 K (fnext r) * nakP K r = nakP K r ∧
    nakA1 K r * nakA0 K r = 0 ∧
    nakA1 K (fnext r) * nakP K r = 0 ∧
    nakP K r * nakA0 K r = 0 ∧
    nakE0 K r * nakE0 K r = nakE0 K r ∧
    nakE1 K r * nakE1 K r = nakE1 K r := by
  have dself : ∀ (s t : Fin m), nakDelta t (1 : K) s * nakDelta t (1 : K) s =
      nakDelta t (1 : K) s := fun s t => by by_cases h : s = t <;> simp [nakDelta, h]
  have dfn : ∀ s : Fin m, nakDelta (fnext r) (1 : K) (fnext s) * nakDelta r (1 : K) s =
      nakDelta r (1 : K) s := fun s => by
    by_cases h : s = r
    · simp [nakDelta, h]
    · simp [nakDelta, h, show fnext s ≠ fnext r from fun hf => h (fnext_injective hf)]
  simp only [nak_mul_def, nak_zero_def, nakE0, nakE1, nakA0, nakA1, nakP, Pi.zero_apply,
    mul_zero, zero_mul, add_zero, zero_add, dself, dfn]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `NakAlg K m` is connected for `m >= 2`: its only central idempotents are `0` and `1`. -/
private lemma nakAlg_connected (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m) :
    Nontrivial (NakAlg K m) ∧
      ∀ z : NakAlg K m, (∀ x : NakAlg K m, z * x = x * z) → z * z = z → z = 0 ∨ z = 1 := by
  let r0 : Fin m := ⟨0, by omega⟩
  refine ⟨⟨0, 1, fun h => zero_ne_one (congrFun (congrArg NakAlg.e0 h) r0)⟩, fun z hcomm hid => ?_⟩
  have ha0 : ∀ r : Fin m, z.a0 r = 0 := fun r => by
    have h := congrFun (congrArg NakAlg.a0 (hcomm (nakE0 K r))) r
    change z.e1 r * 0 + z.a0 r * nakDelta r 1 r = 0 * z.a0 r + 0 * z.e0 r at h
    simpa [nakDelta] using h
  have ha1 : ∀ r : Fin m, z.a1 r = 0 := fun r => by
    have h := congrFun (congrArg NakAlg.a1 (hcomm (nakE1 K r))) r
    change z.e0 (fnext r) * 0 + z.a1 r * nakDelta r 1 r = 0 * z.a1 r + 0 * z.e1 r at h
    simpa [nakDelta] using h
  have hp : ∀ r : Fin m, z.p r = 0 := fun r => by
    have h := congrFun (congrArg NakAlg.p (hcomm (nakE1 K r))) r
    have hne : fnext r ≠ r := fnext_ne_self hm r
    change z.e1 (fnext r) * 0 + z.a0 (fnext r) * 0 + z.p r * nakDelta r 1 r =
      nakDelta r 1 (fnext r) * z.p r + 0 * z.a1 r + 0 * z.e1 r at h
    simpa [nakDelta, hne] using h
  have he10 : ∀ r : Fin m, z.e1 r = z.e0 r := fun r => by
    have h := congrFun (congrArg NakAlg.a0 (hcomm (nakA0 K r))) r
    change z.e1 r * nakDelta r 1 r + z.a0 r * 0 = 0 * z.a0 r + nakDelta r 1 r * z.e0 r at h
    simpa [nakDelta] using h
  have hstep : ∀ r : Fin m, z.e0 (fnext r) = z.e1 r := fun r => by
    have h := congrFun (congrArg NakAlg.a1 (hcomm (nakA1 K r))) r
    change z.e0 (fnext r) * nakDelta r 1 r + z.a1 r * 0 =
      0 * z.a1 r + nakDelta r 1 r * z.e1 r at h
    simpa [nakDelta] using h
  have hconst : ∀ (k : ℕ) (hk : k < m), z.e0 ⟨k, hk⟩ = z.e0 r0 := by
    intro k
    induction k with
    | zero => intro hk; exact congrArg z.e0 (by apply Fin.ext; rfl)
    | succ k ih =>
      intro hk
      have hfk : fnext (⟨k, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := by
        apply Fin.ext; simp [fnext, Nat.mod_eq_of_lt hk]
      rw [← hfk, hstep, he10, ih (by omega)]
  have hc2 : z.e0 r0 * z.e0 r0 = z.e0 r0 := congrFun (congrArg NakAlg.e0 hid) r0
  rcases mul_eq_zero.mp (show (z.e0 r0 - 1) * z.e0 r0 = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact hc2) with hc1 | hc0
  · right
    have hc : z.e0 r0 = 1 := sub_eq_zero.mp hc1
    apply NakAlg.ext <;> funext r
    · exact (hconst r.1 r.2).trans hc
    · exact (he10 r).trans ((hconst r.1 r.2).trans hc)
    · exact ha0 r
    · exact ha1 r
    · exact hp r
  · left
    apply NakAlg.ext <;> funext r
    · exact (hconst r.1 r.2).trans hc0
    · exact (he10 r).trans ((hconst r.1 r.2).trans hc0)
    · exact ha0 r
    · exact ha1 r
    · exact hp r

/-- The `5m` pairwise non-isomorphic uniserial modules over `NakAlg K m` (`m >= 2`):
`NakS0 r` (even simple), `NakS1 r` (odd simple), `NakP0 r` (length-`2` even projective),
`NakM12 r` (length-`2` odd uniserial), and `NakP1 r` (length-`3` odd projective-injective). -/
private structure NakS0 (K : Type u) (m : ℕ) (r : Fin m) : Type u where
  u : K

private lemma NakS0.ext {K : Type u} {m : ℕ} {r : Fin m} {x y : NakS0 K m r}
    (hu : x.u = y.u) : x = y := by cases x; cases y; cases hu; rfl

private structure NakS1 (K : Type u) (m : ℕ) (r : Fin m) : Type u where
  u : K

private lemma NakS1.ext {K : Type u} {m : ℕ} {r : Fin m} {x y : NakS1 K m r}
    (hu : x.u = y.u) : x = y := by cases x; cases y; cases hu; rfl

private structure NakP0 (K : Type u) (m : ℕ) (r : Fin m) : Type u where
  u : K
  v : K

private lemma NakP0.ext {K : Type u} {m : ℕ} {r : Fin m} {x y : NakP0 K m r}
    (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by cases x; cases y; cases hu; cases hv; rfl

private structure NakM12 (K : Type u) (m : ℕ) (r : Fin m) : Type u where
  u : K
  v : K

private lemma NakM12.ext {K : Type u} {m : ℕ} {r : Fin m} {x y : NakM12 K m r}
    (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by cases x; cases y; cases hu; cases hv; rfl

private structure NakP1 (K : Type u) (m : ℕ) (r : Fin m) : Type u where
  u : K
  v : K
  w : K

private lemma NakP1.ext {K : Type u} {m : ℕ} {r : Fin m} {x y : NakP1 K m r}
    (hu : x.u = y.u) (hv : x.v = y.v) (hw : x.w = y.w) : x = y := by
  cases x; cases y; cases hu; cases hv; cases hw; rfl

private instance nakS0AddCommGroup (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    AddCommGroup (NakS0 K m r) where
  zero := ⟨0⟩
  add x y := ⟨x.u + y.u⟩
  neg x := ⟨-x.u⟩
  sub x y := ⟨x.u - y.u⟩
  nsmul n x := ⟨n • x.u⟩
  zsmul n x := ⟨n • x.u⟩
  add_assoc _ _ _ := by apply NakS0.ext; exact add_assoc _ _ _
  zero_add _ := by apply NakS0.ext; exact zero_add _
  add_zero _ := by apply NakS0.ext; exact add_zero _
  add_comm _ _ := by apply NakS0.ext; exact add_comm _ _
  neg_add_cancel _ := by apply NakS0.ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply NakS0.ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply NakS0.ext; exact zero_nsmul _
  nsmul_succ n _ := by apply NakS0.ext; exact succ_nsmul _ _
  zsmul_zero' _ := by apply NakS0.ext; exact zero_zsmul _
  zsmul_succ' n _ := by apply NakS0.ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply NakS0.ext; exact SubNegMonoid.zsmul_neg' n _

private instance nakS0Module (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module (NakAlg K m) (NakS0 K m r) where
  smul a x := ⟨a.e0 r * x.u⟩
  one_smul x := by apply NakS0.ext; exact one_mul x.u
  mul_smul a b x := by apply NakS0.ext; exact mul_assoc (a.e0 r) (b.e0 r) x.u
  smul_zero a := by apply NakS0.ext; exact mul_zero (a.e0 r)
  smul_add a x y := by apply NakS0.ext; exact mul_add (a.e0 r) x.u y.u
  add_smul a b x := by apply NakS0.ext; exact add_mul (a.e0 r) (b.e0 r) x.u
  zero_smul x := by apply NakS0.ext; exact zero_mul x.u

private instance nakS1AddCommGroup (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    AddCommGroup (NakS1 K m r) where
  zero := ⟨0⟩
  add x y := ⟨x.u + y.u⟩
  neg x := ⟨-x.u⟩
  sub x y := ⟨x.u - y.u⟩
  nsmul n x := ⟨n • x.u⟩
  zsmul n x := ⟨n • x.u⟩
  add_assoc _ _ _ := by apply NakS1.ext; exact add_assoc _ _ _
  zero_add _ := by apply NakS1.ext; exact zero_add _
  add_zero _ := by apply NakS1.ext; exact add_zero _
  add_comm _ _ := by apply NakS1.ext; exact add_comm _ _
  neg_add_cancel _ := by apply NakS1.ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply NakS1.ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply NakS1.ext; exact zero_nsmul _
  nsmul_succ n _ := by apply NakS1.ext; exact succ_nsmul _ _
  zsmul_zero' _ := by apply NakS1.ext; exact zero_zsmul _
  zsmul_succ' n _ := by apply NakS1.ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply NakS1.ext; exact SubNegMonoid.zsmul_neg' n _

private instance nakS1Module (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module (NakAlg K m) (NakS1 K m r) where
  smul a x := ⟨a.e1 r * x.u⟩
  one_smul x := by apply NakS1.ext; exact one_mul x.u
  mul_smul a b x := by apply NakS1.ext; exact mul_assoc (a.e1 r) (b.e1 r) x.u
  smul_zero a := by apply NakS1.ext; exact mul_zero (a.e1 r)
  smul_add a x y := by apply NakS1.ext; exact mul_add (a.e1 r) x.u y.u
  add_smul a b x := by apply NakS1.ext; exact add_mul (a.e1 r) (b.e1 r) x.u
  zero_smul x := by apply NakS1.ext; exact zero_mul x.u

private instance nakP0AddCommGroup (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    AddCommGroup (NakP0 K m r) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.u + y.u, x.v + y.v⟩
  neg x := ⟨-x.u, -x.v⟩
  sub x y := ⟨x.u - y.u, x.v - y.v⟩
  nsmul n x := ⟨n • x.u, n • x.v⟩
  zsmul n x := ⟨n • x.u, n • x.v⟩
  add_assoc _ _ _ := by apply NakP0.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply NakP0.ext <;> exact zero_add _
  add_zero _ := by apply NakP0.ext <;> exact add_zero _
  add_comm _ _ := by apply NakP0.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply NakP0.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply NakP0.ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply NakP0.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply NakP0.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply NakP0.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply NakP0.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply NakP0.ext <;> exact SubNegMonoid.zsmul_neg' n _

private instance nakP0Module (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module (NakAlg K m) (NakP0 K m r) where
  smul a x := ⟨a.e0 r * x.u, a.e1 r * x.v + a.a0 r * x.u⟩
  one_smul x := by
    apply NakP0.ext
    · exact one_mul x.u
    · change 1 * x.v + 0 * x.u = x.v; ring
  mul_smul a b x := by
    apply NakP0.ext
    · exact mul_assoc _ _ _
    · change (a.e1 r * b.e1 r) * x.v + (a.e1 r * b.a0 r + a.a0 r * b.e0 r) * x.u =
        a.e1 r * (b.e1 r * x.v + b.a0 r * x.u) + a.a0 r * (b.e0 r * x.u); ring
  smul_zero a := by
    apply NakP0.ext
    · exact mul_zero _
    · change a.e1 r * 0 + a.a0 r * 0 = 0; ring
  smul_add a x y := by
    apply NakP0.ext
    · exact mul_add _ _ _
    · change a.e1 r * (x.v + y.v) + a.a0 r * (x.u + y.u) =
        (a.e1 r * x.v + a.a0 r * x.u) + (a.e1 r * y.v + a.a0 r * y.u); ring
  add_smul a b x := by
    apply NakP0.ext
    · exact add_mul _ _ _
    · change (a.e1 r + b.e1 r) * x.v + (a.a0 r + b.a0 r) * x.u =
        (a.e1 r * x.v + a.a0 r * x.u) + (b.e1 r * x.v + b.a0 r * x.u); ring
  zero_smul x := by
    apply NakP0.ext
    · exact zero_mul _
    · change 0 * x.v + 0 * x.u = 0; ring

private instance nakM12AddCommGroup (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    AddCommGroup (NakM12 K m r) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.u + y.u, x.v + y.v⟩
  neg x := ⟨-x.u, -x.v⟩
  sub x y := ⟨x.u - y.u, x.v - y.v⟩
  nsmul n x := ⟨n • x.u, n • x.v⟩
  zsmul n x := ⟨n • x.u, n • x.v⟩
  add_assoc _ _ _ := by apply NakM12.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply NakM12.ext <;> exact zero_add _
  add_zero _ := by apply NakM12.ext <;> exact add_zero _
  add_comm _ _ := by apply NakM12.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply NakM12.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply NakM12.ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply NakM12.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply NakM12.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply NakM12.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply NakM12.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply NakM12.ext <;> exact SubNegMonoid.zsmul_neg' n _

private instance nakM12Module (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module (NakAlg K m) (NakM12 K m r) where
  smul a x := ⟨a.e1 r * x.u, a.e0 (fnext r) * x.v + a.a1 r * x.u⟩
  one_smul x := by
    apply NakM12.ext
    · exact one_mul x.u
    · change 1 * x.v + 0 * x.u = x.v; ring
  mul_smul a b x := by
    apply NakM12.ext
    · exact mul_assoc _ _ _
    · change (a.e0 (fnext r) * b.e0 (fnext r)) * x.v +
          (a.e0 (fnext r) * b.a1 r + a.a1 r * b.e1 r) * x.u =
        a.e0 (fnext r) * (b.e0 (fnext r) * x.v + b.a1 r * x.u) + a.a1 r * (b.e1 r * x.u); ring
  smul_zero a := by
    apply NakM12.ext
    · exact mul_zero _
    · change a.e0 (fnext r) * 0 + a.a1 r * 0 = 0; ring
  smul_add a x y := by
    apply NakM12.ext
    · exact mul_add _ _ _
    · change a.e0 (fnext r) * (x.v + y.v) + a.a1 r * (x.u + y.u) =
        (a.e0 (fnext r) * x.v + a.a1 r * x.u) + (a.e0 (fnext r) * y.v + a.a1 r * y.u); ring
  add_smul a b x := by
    apply NakM12.ext
    · exact add_mul _ _ _
    · change (a.e0 (fnext r) + b.e0 (fnext r)) * x.v + (a.a1 r + b.a1 r) * x.u =
        (a.e0 (fnext r) * x.v + a.a1 r * x.u) + (b.e0 (fnext r) * x.v + b.a1 r * x.u); ring
  zero_smul x := by
    apply NakM12.ext
    · exact zero_mul _
    · change 0 * x.v + 0 * x.u = 0; ring

private instance nakP1AddCommGroup (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    AddCommGroup (NakP1 K m r) where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.u + y.u, x.v + y.v, x.w + y.w⟩
  neg x := ⟨-x.u, -x.v, -x.w⟩
  sub x y := ⟨x.u - y.u, x.v - y.v, x.w - y.w⟩
  nsmul n x := ⟨n • x.u, n • x.v, n • x.w⟩
  zsmul n x := ⟨n • x.u, n • x.v, n • x.w⟩
  add_assoc _ _ _ := by apply NakP1.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply NakP1.ext <;> exact zero_add _
  add_zero _ := by apply NakP1.ext <;> exact add_zero _
  add_comm _ _ := by apply NakP1.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply NakP1.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply NakP1.ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply NakP1.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply NakP1.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply NakP1.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply NakP1.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply NakP1.ext <;> exact SubNegMonoid.zsmul_neg' n _

private instance nakP1Module (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module (NakAlg K m) (NakP1 K m r) where
  smul a x :=
    ⟨a.e1 r * x.u,
      a.e0 (fnext r) * x.v + a.a1 r * x.u,
      a.e1 (fnext r) * x.w + a.a0 (fnext r) * x.v + a.p r * x.u⟩
  one_smul x := by
    apply NakP1.ext
    · exact one_mul x.u
    · change 1 * x.v + 0 * x.u = x.v; ring
    · change 1 * x.w + 0 * x.v + 0 * x.u = x.w; ring
  mul_smul a b x := by
    apply NakP1.ext
    · exact mul_assoc _ _ _
    · change (a.e0 (fnext r) * b.e0 (fnext r)) * x.v +
          (a.e0 (fnext r) * b.a1 r + a.a1 r * b.e1 r) * x.u =
        a.e0 (fnext r) * (b.e0 (fnext r) * x.v + b.a1 r * x.u) + a.a1 r * (b.e1 r * x.u); ring
    · change (a.e1 (fnext r) * b.e1 (fnext r)) * x.w +
          (a.e1 (fnext r) * b.a0 (fnext r) + a.a0 (fnext r) * b.e0 (fnext r)) * x.v +
          (a.e1 (fnext r) * b.p r + a.a0 (fnext r) * b.a1 r + a.p r * b.e1 r) * x.u =
        a.e1 (fnext r) * (b.e1 (fnext r) * x.w + b.a0 (fnext r) * x.v + b.p r * x.u) +
          a.a0 (fnext r) * (b.e0 (fnext r) * x.v + b.a1 r * x.u) +
          a.p r * (b.e1 r * x.u); ring
  smul_zero a := by
    apply NakP1.ext
    · exact mul_zero _
    · change a.e0 (fnext r) * 0 + a.a1 r * 0 = 0; ring
    · change a.e1 (fnext r) * 0 + a.a0 (fnext r) * 0 + a.p r * 0 = 0; ring
  smul_add a x y := by
    apply NakP1.ext
    · exact mul_add _ _ _
    · change a.e0 (fnext r) * (x.v + y.v) + a.a1 r * (x.u + y.u) =
        (a.e0 (fnext r) * x.v + a.a1 r * x.u) + (a.e0 (fnext r) * y.v + a.a1 r * y.u); ring
    · change a.e1 (fnext r) * (x.w + y.w) + a.a0 (fnext r) * (x.v + y.v) +
          a.p r * (x.u + y.u) =
        (a.e1 (fnext r) * x.w + a.a0 (fnext r) * x.v + a.p r * x.u) +
          (a.e1 (fnext r) * y.w + a.a0 (fnext r) * y.v + a.p r * y.u); ring
  add_smul a b x := by
    apply NakP1.ext
    · exact add_mul _ _ _
    · change (a.e0 (fnext r) + b.e0 (fnext r)) * x.v + (a.a1 r + b.a1 r) * x.u =
        (a.e0 (fnext r) * x.v + a.a1 r * x.u) + (b.e0 (fnext r) * x.v + b.a1 r * x.u); ring
    · change (a.e1 (fnext r) + b.e1 (fnext r)) * x.w +
          (a.a0 (fnext r) + b.a0 (fnext r)) * x.v + (a.p r + b.p r) * x.u =
        (a.e1 (fnext r) * x.w + a.a0 (fnext r) * x.v + a.p r * x.u) +
          (b.e1 (fnext r) * x.w + b.a0 (fnext r) * x.v + b.p r * x.u); ring
  zero_smul x := by
    apply NakP1.ext
    · exact zero_mul _
    · change 0 * x.v + 0 * x.u = 0; ring
    · change 0 * x.w + 0 * x.v + 0 * x.u = 0; ring

private instance nakS0Nontrivial (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Nontrivial (NakS0 K m r) := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg NakS0.u h)⟩

private instance nakS1Nontrivial (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Nontrivial (NakS1 K m r) := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg NakS1.u h)⟩

private instance nakP0Nontrivial (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Nontrivial (NakP0 K m r) := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg NakP0.u h)⟩

private instance nakM12Nontrivial (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Nontrivial (NakM12 K m r) := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg NakM12.u h)⟩

private instance nakP1Nontrivial (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Nontrivial (NakP1 K m r) :=
  ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, fun h => zero_ne_one (congrArg NakP1.u h)⟩

/-- `NakP0 K m r` and `NakP1 K m r` are projective left `NakAlg K m`-modules. -/
private lemma nakP0_projective (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Projective (ModuleCat.of (NakAlg K m) (NakP0 K m r)) := by
  let ι : NakP0 K m r →ₗ[NakAlg K m] NakAlg K m :=
    { toFun := fun x => ⟨nakDelta r x.u, 0, nakDelta r x.v, 0, 0⟩
      map_add' := fun x y => by
        rw [nak_add_def]
        apply NakAlg.ext <;> funext s <;>
          simp only [show (x + y).u = x.u + y.u from rfl, show (x + y).v = x.v + y.v from rfl,
            nakDelta, Pi.add_apply] <;>
          by_cases hs : s = r <;> simp [hs]
      map_smul' := fun a x => by
        change _ = a * _
        rw [nak_mul_def]
        apply NakAlg.ext <;> funext s <;>
          simp only [show (a • x).u = a.e0 r * x.u from rfl,
            show (a • x).v = a.e1 r * x.v + a.a0 r * x.u from rfl,
            nakDelta, Pi.zero_apply, mul_zero, add_zero] <;>
          by_cases hs : s = r <;> simp [hs] }
  let π : NakAlg K m →ₗ[NakAlg K m] NakP0 K m r :=
    { toFun := fun a => ⟨a.e0 r, a.a0 r⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact projective_of_retract_self ι π fun x =>
    NakP0.ext (by change nakDelta r x.u r = x.u; simp [nakDelta])
      (by change nakDelta r x.v r = x.v; simp [nakDelta])

private lemma nakP1_projective (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Projective (ModuleCat.of (NakAlg K m) (NakP1 K m r)) := by
  let ι : NakP1 K m r →ₗ[NakAlg K m] NakAlg K m :=
    { toFun := fun x => ⟨0, nakDelta r x.u, 0, nakDelta r x.v, nakDelta r x.w⟩
      map_add' := fun x y => by
        rw [nak_add_def]
        apply NakAlg.ext <;> funext s <;>
          simp only [show (x + y).u = x.u + y.u from rfl, show (x + y).v = x.v + y.v from rfl,
            show (x + y).w = x.w + y.w from rfl, nakDelta, Pi.add_apply] <;>
          by_cases hs : s = r <;> simp [hs]
      map_smul' := fun a x => by
        change _ = a * _
        rw [nak_mul_def]
        apply NakAlg.ext <;> funext s <;>
          simp only [show (a • x).u = a.e1 r * x.u from rfl,
            show (a • x).v = a.e0 (fnext r) * x.v + a.a1 r * x.u from rfl,
            show (a • x).w = a.e1 (fnext r) * x.w + a.a0 (fnext r) * x.v + a.p r * x.u from rfl,
            nakDelta, Pi.zero_apply, mul_zero, add_zero] <;>
          by_cases hs : s = r <;> simp [hs] }
  let π : NakAlg K m →ₗ[NakAlg K m] NakP1 K m r :=
    { toFun := fun a => ⟨a.e1 r, a.a1 r, a.p r⟩,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact projective_of_retract_self ι π fun x =>
    NakP1.ext (by change nakDelta r x.u r = x.u; simp [nakDelta])
      (by change nakDelta r x.v r = x.v; simp [nakDelta])
      (by change nakDelta r x.w r = x.w; simp [nakDelta])

private lemma nakS0_zero {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakS0 K m r).u = 0 := rfl
private lemma nakS1_zero {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakS1 K m r).u = 0 := rfl
private lemma nakP0_zero_u {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakP0 K m r).u = 0 := rfl
private lemma nakP0_zero_v {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakP0 K m r).v = 0 := rfl
private lemma nakM12_zero_u {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakM12 K m r).u = 0 := rfl
private lemma nakM12_zero_v {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakM12 K m r).v = 0 := rfl
private lemma nakP1_zero_u {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakP1 K m r).u = 0 := rfl
private lemma nakP1_zero_v {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakP1 K m r).v = 0 := rfl
private lemma nakP1_zero_w {K : Type u} [Field K] {m : ℕ} {r : Fin m} :
    (0 : NakP1 K m r).w = 0 := rfl
private lemma nakS0_smul {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (a : NakAlg K m) (x : NakS0 K m r) : a • x = ⟨a.e0 r * x.u⟩ := rfl
private lemma nakS1_smul {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (a : NakAlg K m) (x : NakS1 K m r) : a • x = ⟨a.e1 r * x.u⟩ := rfl
private lemma nakP0_smul {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (a : NakAlg K m) (x : NakP0 K m r) :
    a • x = ⟨a.e0 r * x.u, a.e1 r * x.v + a.a0 r * x.u⟩ := rfl
private lemma nakM12_smul {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (a : NakAlg K m) (x : NakM12 K m r) :
    a • x = ⟨a.e1 r * x.u, a.e0 (fnext r) * x.v + a.a1 r * x.u⟩ := rfl
private lemma nakP1_smul {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (a : NakAlg K m) (x : NakP1 K m r) :
    a • x = ⟨a.e1 r * x.u, a.e0 (fnext r) * x.v + a.a1 r * x.u,
      a.e1 (fnext r) * x.w + a.a0 (fnext r) * x.v + a.p r * x.u⟩ := rfl
private lemma nakP0_add {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (x y : NakP0 K m r) : x + y = ⟨x.u + y.u, x.v + y.v⟩ := rfl
private lemma nakM12_add {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (x y : NakM12 K m r) : x + y = ⟨x.u + y.u, x.v + y.v⟩ := rfl
private lemma nakP1_add {K : Type u} [Field K] {m : ℕ} {r : Fin m}
    (x y : NakP1 K m r) : x + y = ⟨x.u + y.u, x.v + y.v, x.w + y.w⟩ := rfl

/-- All `5m` uniserial modules are finite-dimensional over `K`. -/
private lemma nakS0_finite (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (NakAlg K m))).obj
      (ModuleCat.of (NakAlg K m) (NakS0 K m r))) :=
  finite_restrictScalars_of_fg (fun _ : Fin 1 => (⟨1⟩ : NakS0 K m r)) fun x =>
    ⟨fun _ => x.u, by
      rw [Fin.sum_univ_one, nak_algebraMap_apply, nakS0_smul]
      exact NakS0.ext (mul_one x.u).symm⟩

private lemma nakS1_finite (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (NakAlg K m))).obj
      (ModuleCat.of (NakAlg K m) (NakS1 K m r))) :=
  finite_restrictScalars_of_fg (fun _ : Fin 1 => (⟨1⟩ : NakS1 K m r)) fun x =>
    ⟨fun _ => x.u, by
      rw [Fin.sum_univ_one, nak_algebraMap_apply, nakS1_smul]
      exact NakS1.ext (mul_one x.u).symm⟩

private lemma nakP0_finite (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (NakAlg K m))).obj
      (ModuleCat.of (NakAlg K m) (NakP0 K m r))) :=
  finite_restrictScalars_of_fg
    (fun i : Fin 2 => match i with | 0 => (⟨1, 0⟩ : NakP0 K m r) | 1 => ⟨0, 1⟩)
    fun x => ⟨fun i => match i with | 0 => x.u | 1 => x.v, by
      rw [Fin.sum_univ_two]
      simp only [nak_algebraMap_apply, nakP0_smul, nakP0_add, Pi.zero_apply]
      exact NakP0.ext (by ring) (by ring)⟩

private lemma nakM12_finite (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (NakAlg K m))).obj
      (ModuleCat.of (NakAlg K m) (NakM12 K m r))) :=
  finite_restrictScalars_of_fg
    (fun i : Fin 2 => match i with | 0 => (⟨1, 0⟩ : NakM12 K m r) | 1 => ⟨0, 1⟩)
    fun x => ⟨fun i => match i with | 0 => x.u | 1 => x.v, by
      rw [Fin.sum_univ_two]
      simp only [nak_algebraMap_apply, nakM12_smul, nakM12_add, Pi.zero_apply]
      exact NakM12.ext (by ring) (by ring)⟩

private lemma nakP1_finite (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (NakAlg K m))).obj
      (ModuleCat.of (NakAlg K m) (NakP1 K m r))) :=
  finite_restrictScalars_of_fg
    (fun i : Fin 3 => match i with
      | 0 => (⟨1, 0, 0⟩ : NakP1 K m r) | 1 => ⟨0, 1, 0⟩ | 2 => ⟨0, 0, 1⟩)
    fun x => ⟨fun i => match i with | 0 => x.u | 1 => x.v | 2 => x.w, by
      rw [Fin.sum_univ_three]
      simp only [nak_algebraMap_apply, nakP1_smul, nakP1_add, Pi.zero_apply]
      exact NakP1.ext (by ring) (by ring) (by ring)⟩

/-- Every endomorphism of each of the `5m` uniserial modules (`m >= 2`) is scalar. -/
private lemma nakS0_scalar_end (K : Type u) [Field K] (m : ℕ) (r : Fin m)
    (f : ModuleCat.of (NakAlg K m) (NakS0 K m r) ⟶
      ModuleCat.of (NakAlg K m) (NakS0 K m r)) :
    ∃ c : K, ∀ x : NakS0 K m r, f x = algebraMap K (NakAlg K m) c • x := by
  refine ⟨(f ⟨1⟩).u, fun x => ?_⟩
  have hx : x = algebraMap K (NakAlg K m) x.u • (⟨1⟩ : NakS0 K m r) := by
    rw [nak_algebraMap_apply, nakS0_smul]; exact NakS0.ext (mul_one x.u).symm
  conv_lhs => rw [hx]
  rw [map_smul, nak_algebraMap_apply, nak_algebraMap_apply, nakS0_smul, nakS0_smul]
  exact NakS0.ext (mul_comm _ _)

private lemma nakS1_scalar_end (K : Type u) [Field K] (m : ℕ) (r : Fin m)
    (f : ModuleCat.of (NakAlg K m) (NakS1 K m r) ⟶
      ModuleCat.of (NakAlg K m) (NakS1 K m r)) :
    ∃ c : K, ∀ x : NakS1 K m r, f x = algebraMap K (NakAlg K m) c • x := by
  refine ⟨(f ⟨1⟩).u, fun x => ?_⟩
  have hx : x = algebraMap K (NakAlg K m) x.u • (⟨1⟩ : NakS1 K m r) := by
    rw [nak_algebraMap_apply, nakS1_smul]; exact NakS1.ext (mul_one x.u).symm
  conv_lhs => rw [hx]
  rw [map_smul, nak_algebraMap_apply, nak_algebraMap_apply, nakS1_smul, nakS1_smul]
  exact NakS1.ext (mul_comm _ _)

private lemma nakP0_scalar_end (K : Type u) [Field K] (m : ℕ) (r : Fin m)
    (f : ModuleCat.of (NakAlg K m) (NakP0 K m r) ⟶
      ModuleCat.of (NakAlg K m) (NakP0 K m r)) :
    ∃ c : K, ∀ x : NakP0 K m r, f x = algebraMap K (NakAlg K m) c • x := by
  refine ⟨(f ⟨1, 0⟩).u, fun x => ?_⟩
  have hx : x = (⟨fun _ => x.u, 0, fun _ => x.v, 0, 0⟩ : NakAlg K m) •
      (⟨1, 0⟩ : NakP0 K m r) := by
    rw [nakP0_smul]; exact NakP0.ext (by simp) (by simp)
  conv_lhs => rw [hx]
  rw [map_smul, nak_algebraMap_apply, nakP0_smul, nakP0_smul]
  exact NakP0.ext (by ring) (by simp [mul_comm])

private lemma nakM12_scalar_end (K : Type u) [Field K] (m : ℕ) (r : Fin m)
    (f : ModuleCat.of (NakAlg K m) (NakM12 K m r) ⟶
      ModuleCat.of (NakAlg K m) (NakM12 K m r)) :
    ∃ c : K, ∀ x : NakM12 K m r, f x = algebraMap K (NakAlg K m) c • x := by
  refine ⟨(f ⟨1, 0⟩).u, fun x => ?_⟩
  have hx : x = (⟨0, fun _ => x.u, 0, fun _ => x.v, 0⟩ : NakAlg K m) •
      (⟨1, 0⟩ : NakM12 K m r) := by
    rw [nakM12_smul]; exact NakM12.ext (by simp) (by simp)
  conv_lhs => rw [hx]
  rw [map_smul, nak_algebraMap_apply, nakM12_smul, nakM12_smul]
  exact NakM12.ext (by ring) (by simp [mul_comm])

private lemma nakP1_scalar_end (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m) (r : Fin m)
    (f : ModuleCat.of (NakAlg K m) (NakP1 K m r) ⟶
      ModuleCat.of (NakAlg K m) (NakP1 K m r)) :
    ∃ c : K, ∀ x : NakP1 K m r, f x = algebraMap K (NakAlg K m) c • x := by
  have hne : fnext r ≠ r := fnext_ne_self hm r
  refine ⟨(f ⟨1, 0, 0⟩).u, fun x => ?_⟩
  have hx : x = (⟨0, nakDelta r x.u, 0, fun _ => x.v, fun _ => x.w⟩ : NakAlg K m) •
      (⟨1, 0, 0⟩ : NakP1 K m r) := by
    rw [nakP1_smul]; exact NakP1.ext (by simp [nakDelta]) (by simp) (by simp [nakDelta])
  conv_lhs => rw [hx]
  rw [map_smul, nak_algebraMap_apply, nakP1_smul, nakP1_smul]
  exact NakP1.ext (by simp [nakDelta, mul_comm]) (by simp [mul_comm])
    (by simp [nakDelta, hne, mul_comm])

/-- Canonical projective presentations and vanishing of `Ext^i(M, M)` (`i > 0`) and
`Ext^i(M, Y)` (`i > 2`) for all `5m` uniserial modules over `NakAlg K m` (`m >= 2`). -/
private def nakS1_f (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    NakP0 K m (fnext r) →ₗ[NakAlg K m] NakP1 K m r where
  toFun x := ⟨0, x.u, x.v⟩
  map_add' _ _ := NakP1.ext (add_zero 0).symm rfl rfl
  map_smul' a x := by
    apply NakP1.ext
    · change 0 = a.e1 r * 0; ring
    · change a.e0 (fnext r) * x.u = a.e0 (fnext r) * x.u + a.a1 r * 0; ring
    · change a.e1 (fnext r) * x.v + a.a0 (fnext r) * x.u =
        a.e1 (fnext r) * x.v + a.a0 (fnext r) * x.u + a.p r * 0; ring

private def nakS1_g (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    NakP1 K m r →ₗ[NakAlg K m] NakS1 K m r where
  toFun x := ⟨x.u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma nakP0_hom_eq_zero {K : Type u} [Field K] {m : ℕ} {s : Fin m}
    {Y : Type u} [AddCommGroup Y] [Module (NakAlg K m) Y]
    (hY : ∀ y : Y, nakE0 K s • y = 0) (φ : NakP0 K m s →ₗ[NakAlg K m] Y) :
    ∀ x : NakP0 K m s, φ x = 0 := by
  have h10 : φ ⟨1, 0⟩ = 0 := by
    have he : nakE0 K s • (⟨1, 0⟩ : NakP0 K m s) = ⟨1, 0⟩ := by
      apply NakP0.ext
      · change nakDelta s 1 s * 1 = 1; simp [nakDelta]
      · change 0 * 0 + 0 * 1 = 0; ring
    rw [← he, map_smul, hY]
  intro x
  have hx : x = (⟨fun _ => x.u, 0, fun _ => x.v, 0, 0⟩ : NakAlg K m) •
      (⟨1, 0⟩ : NakP0 K m s) := by
    apply NakP0.ext
    · change x.u = x.u * 1; ring
    · change x.v = 0 * 0 + x.v * 1; ring
  rw [hx, map_smul, h10, smul_zero]

private lemma nakS1_hom_eq_zero {K : Type u} [Field K] {m : ℕ} {s : Fin m}
    {Y : Type u} [AddCommGroup Y] [Module (NakAlg K m) Y]
    (hY : ∀ y : Y, nakE1 K s • y = 0) (φ : NakS1 K m s →ₗ[NakAlg K m] Y) :
    ∀ x : NakS1 K m s, φ x = 0 := by
  have h1 : φ ⟨1⟩ = 0 := by
    have he : nakE1 K s • (⟨1⟩ : NakS1 K m s) = ⟨1⟩ := by
      apply NakS1.ext; change nakDelta s 1 s * 1 = 1; simp [nakDelta]
    rw [← he, map_smul, hY]
  intro x
  have hx : x = algebraMap K (NakAlg K m) x.u • (⟨1⟩ : NakS1 K m s) := by
    rw [nak_algebraMap_apply, nakS1_smul]; exact NakS1.ext (mul_one x.u).symm
  rw [hx, map_smul, h1, smul_zero]

private lemma nakS1_ext_zero {K : Type u} [Field K] {m : ℕ} (r : Fin m)
    {Y : Type u} [AddCommGroup Y] [Module (NakAlg K m) Y]
    (hY : ∀ y : Y, nakE0 K (fnext r) • y = 0) :
    ∀ i : ℕ, 0 < i → Subsingleton
      (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakS1 K m r))
        (ModuleCat.of (NakAlg K m) Y) i) :=
  ext_vanish_pdim_one (nakP0_projective K m (fnext r)) (nakP1_projective K m r)
    (nakS1_f K m r) (nakS1_g K m r)
    (fun _ => rfl)
    (fun x₁ x₂ h => by
      apply NakP0.ext
      · exact congrArg NakP1.v h
      · exact congrArg NakP1.w h)
    (fun y => ⟨⟨y.u, 0, 0⟩, rfl⟩)
    (fun p hp => ⟨⟨p.v, p.w⟩, NakP1.ext (congrArg NakS1.u hp).symm rfl rfl⟩)
    (fun φ => ⟨0, fun x => (nakP0_hom_eq_zero hY φ x).symm⟩)

private lemma nakS1_pdim_le_one (K : Type u) [Field K] (m : ℕ) (r : Fin m)
    (Y : ModuleCat.{u} (NakAlg K m)) (k : ℕ) :
    Subsingleton (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakS1 K m r)) Y (k + 2)) :=
  subsingleton_ext_succ_of_ses Y (nakP1_projective K m r) (nakS1_f K m r) (nakS1_g K m r)
    (fun _ => rfl)
    (fun _ _ h => NakP0.ext (congrArg NakP1.v h) (congrArg NakP1.w h))
    (fun y => ⟨⟨y.u, 0, 0⟩, rfl⟩)
    (fun p hp => ⟨⟨p.v, p.w⟩, NakP1.ext (congrArg NakS1.u hp).symm rfl rfl⟩)
    k (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (nakP0_projective K m (fnext r)) k)

private lemma nakS1_self_ext (K : Type u) [Field K] (m : ℕ) (r : Fin m) :
    ∀ i : ℕ, 0 < i → Subsingleton
      (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakS1 K m r))
        (ModuleCat.of (NakAlg K m) (NakS1 K m r)) i) :=
  nakS1_ext_zero r fun y => by apply NakS1.ext; change 0 * y.u = 0; ring

private lemma nakS0_self_ext (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    (∀ i : ℕ, 0 < i → Subsingleton
      (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakS0 K m r))
        (ModuleCat.of (NakAlg K m) (NakS0 K m r)) i)) ∧
    (∀ (Y : ModuleCat.{u} (NakAlg K m)) (i : ℕ), 2 < i → Subsingleton
      (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakS0 K m r)) Y i)) := by
  let f : NakS1 K m r →ₗ[NakAlg K m] NakP0 K m r :=
    { toFun := fun x => ⟨0, x.u⟩
      map_add' := fun _ _ => by exact NakP0.ext (add_zero 0).symm rfl
      map_smul' := fun a x => by
        apply NakP0.ext
        · change 0 = a.e0 r * 0; ring
        · change a.e1 r * x.u = a.e1 r * x.u + a.a0 r * 0; ring }
  let g : NakP0 K m r →ₗ[NakAlg K m] NakS0 K m r :=
    { toFun := fun x => ⟨x.u⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := fun _ _ h => NakS1.ext (congrArg NakP0.v h)
  have hsurj : Function.Surjective g := fun y => ⟨⟨y.u, 0⟩, rfl⟩
  have hex : ∀ p : NakP0 K m r, g p = 0 → ∃ x, f x = p :=
    fun p hp => ⟨⟨p.v⟩, NakP0.ext (congrArg NakS0.u hp).symm rfl⟩
  have hne : r ≠ fnext r := (fnext_ne_self hm r).symm
  refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
  · match i with
    | 1 =>
      exact subsingleton_ext_one_of_ses (nakP0_projective K m r) f g (fun _ => rfl)
        hinj hsurj hex fun φ =>
          ⟨0, fun x => (nakS1_hom_eq_zero
            (fun y : NakS0 K m r => by apply NakS0.ext; change 0 * y.u = 0; try ring) φ x).symm⟩
    | k + 2 =>
      exact subsingleton_ext_succ_of_ses _ (nakP0_projective K m r) f g (fun _ => rfl)
        hinj hsurj hex k
        (nakS1_ext_zero r (fun y : NakS0 K m r => by
          apply NakS0.ext; change nakDelta (fnext r) 1 r * y.u = 0; simp [nakDelta, hne]) (k +
            1) (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 3 := ⟨i - 3, by omega⟩
    exact subsingleton_ext_succ_of_ses Y (nakP0_projective K m r) f g (fun _ => rfl)
      hinj hsurj hex (k + 1) (nakS1_pdim_le_one K m r Y k)

private lemma nakM12_self_ext (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    (∀ i : ℕ, 0 < i → Subsingleton
      (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakM12 K m r))
        (ModuleCat.of (NakAlg K m) (NakM12 K m r)) i)) ∧
    (∀ (Y : ModuleCat.{u} (NakAlg K m)) (i : ℕ), 2 < i → Subsingleton
      (Abelian.Ext (ModuleCat.of (NakAlg K m) (NakM12 K m r)) Y i)) := by
  let f : NakS1 K m (fnext r) →ₗ[NakAlg K m] NakP1 K m r :=
    { toFun := fun x => ⟨0, 0, x.u⟩
      map_add' := fun _ _ =>
        NakP1.ext (add_zero 0).symm
        (add_zero 0).symm rfl
      map_smul' := fun a x => by
        apply NakP1.ext
        · change 0 = a.e1 r * 0; ring
        · change 0 = a.e0 (fnext r) * 0 + a.a1 r * 0; ring
        · change a.e1 (fnext r) * x.u =
            a.e1 (fnext r) * x.u + a.a0 (fnext r) * 0 + a.p r * 0; ring }
  let g : NakP1 K m r →ₗ[NakAlg K m] NakM12 K m r :=
    { toFun := fun x => ⟨x.u, x.v⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := fun _ _ h => NakS1.ext (congrArg NakP1.w h)
  have hsurj : Function.Surjective g := fun y => ⟨⟨y.u, y.v, 0⟩, rfl⟩
  have hex : ∀ p : NakP1 K m r, g p = 0 → ∃ x, f x = p := fun p hp =>
    ⟨⟨p.w⟩, by
      apply NakP1.ext
      · exact (congrArg NakM12.u hp).symm
      · exact (congrArg NakM12.v hp).symm
      · rfl⟩
  have hne1 : r ≠ fnext r := (fnext_ne_self hm r).symm
  have hne2 : fnext r ≠ fnext (fnext r) := (fnext_ne_self hm (fnext r)).symm
  refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
  · match i with
    | 1 =>
      exact subsingleton_ext_one_of_ses (nakP1_projective K m r) f g (fun _ => rfl)
        hinj hsurj hex fun φ =>
          ⟨0, fun x => (nakS1_hom_eq_zero (fun y : NakM12 K m r => by
            apply NakM12.ext
            · change nakDelta (fnext r) 1 r * y.u = 0; simp [nakDelta, hne1]
            · change 0 * y.v + 0 * y.u = 0; try ring) φ x).symm⟩
    | k + 2 =>
      exact subsingleton_ext_succ_of_ses _ (nakP1_projective K m r) f g (fun _ => rfl)
        hinj hsurj hex k
        (nakS1_ext_zero (fnext r) (fun y : NakM12 K m r => by
          apply NakM12.ext
          · change 0 * y.u = 0; ring
          · change nakDelta (fnext (fnext r)) 1 (fnext r) * y.v + 0 * y.u = 0
            simp [nakDelta, hne2]) (k + 1) (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 3 := ⟨i - 3, by omega⟩
    exact subsingleton_ext_succ_of_ses Y (nakP1_projective K m r) f g (fun _ => rfl)
      hinj hsurj hex (k + 1) (nakS1_pdim_le_one K m (fnext r) Y k)

/-- Indexed list of the `5m` indecomposable left `NakAlg K m`-modules. -/
private def nakInd (K : Type u) [Field K] (m : ℕ) (idx : Fin 5 × Fin m) :
    ModuleCat.{u} (NakAlg K m) :=
  match idx.1 with
  | 0 => ModuleCat.of (NakAlg K m) (NakS0 K m idx.2)
  | 1 => ModuleCat.of (NakAlg K m) (NakS1 K m idx.2)
  | 2 => ModuleCat.of (NakAlg K m) (NakP0 K m idx.2)
  | 3 => ModuleCat.of (NakAlg K m) (NakM12 K m idx.2)
  | 4 => ModuleCat.of (NakAlg K m) (NakP1 K m idx.2)

/-- Isomorphism invariants (`E0 s ≠ 0`, `E1 s ≠ 0`) show that the `5m` modules `nakInd`
are pairwise non-isomorphic whenever `m >= 2`. -/
private lemma smul_ne_zero_iff_of_iso {A : Type u} [Ring A] {M N : ModuleCat.{u} A}
    (e : M ≅ N) (a : A) : (∃ x : M, a • x ≠ 0) ↔ (∃ y : N, a • y ≠ 0) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e.hom x, fun h => hx ?_⟩
    have h1 : e.inv (a • e.hom x) = 0 := by rw [h, map_zero]
    rw [← map_smul, show e.hom (a • x) = a • e.hom x from map_smul e.hom.hom a x] at h1
    have h2 : e.inv (e.hom (a • x)) = a • x :=
      congrArg (fun q : M ⟶ M => q (a • x)) e.hom_inv_id
    rw [map_smul] at h2
    exact h2.symm.trans h1
  · rintro ⟨y, hy⟩
    refine ⟨e.inv y, fun h => hy ?_⟩
    have h1 : e.hom (a • e.inv y) = 0 := by rw [h, map_zero]
    have h2 : e.hom (e.inv (a • y)) = a • y :=
      congrArg (fun q : N ⟶ N => q (a • y)) e.inv_hom_id
    rw [map_smul] at h2
    exact h2.symm.trans h1

private lemma nakInd_e0_supp (K : Type u) [Field K] (m : ℕ) (idx : Fin 5 × Fin m) (s : Fin m) :
    (∃ x : nakInd K m idx, nakE0 K s • x ≠ 0) ↔
      (idx.1 = 0 ∧ s = idx.2) ∨ (idx.1 = 2 ∧ s = idx.2) ∨
      (idx.1 = 3 ∧ s = fnext idx.2) ∨ (idx.1 = 4 ∧ s = fnext idx.2) := by
  rcases idx with ⟨t, r⟩
  fin_cases t
  · simp only [nakInd, Fin.isValue, true_and, Fin.zero_eta, Fin.reduceEq, false_and, or_false]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakS0.ext ?_), ?_⟩
    · change nakDelta s 1 r * x.u = 0; simp [nakDelta, Ne.symm hne]
    · rintro rfl
      refine ⟨(⟨1⟩ : NakS0 K m s), fun h => one_ne_zero (α := K) ?_⟩
      have hu : nakDelta s (1 : K) s * 1 = 0 := congrArg NakS0.u h
      simp [nakDelta] at hu
  · simp only [nakInd, Fin.isValue, Fin.mk_one, Fin.reduceEq, false_and, or_self, iff_false,
      not_exists, not_not]
    exact fun x => NakS1.ext (zero_mul x.u)
  · simp only [nakInd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and,
      or_false, false_or]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakP0.ext ?_ ?_), ?_⟩
    · change nakDelta s 1 r * x.u = 0; simp [nakDelta, Ne.symm hne]
    · change (0 : K) * x.v + 0 * x.u = 0; ring
    · rintro rfl
      refine ⟨(⟨1, 0⟩ : NakP0 K m s), fun h => one_ne_zero (α := K) ?_⟩
      have hu : nakDelta s (1 : K) s * 1 = 0 := congrArg NakP0.u h
      simp [nakDelta] at hu
  · simp only [nakInd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and,
      or_false, false_or]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakM12.ext ?_ ?_), ?_⟩
    · change (0 : K) * x.u = 0; ring
    · change nakDelta s 1 (fnext r) * x.v + 0 * x.u = 0; simp [nakDelta, Ne.symm hne]
    · rintro rfl
      refine ⟨(⟨0, 1⟩ : NakM12 K m r), fun h => one_ne_zero (α := K) ?_⟩
      have hv : nakDelta (fnext r) (1 : K) (fnext r) * 1 + 0 * 0 = 0 := congrArg NakM12.v h
      simp [nakDelta] at hv
  · simp only [nakInd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and, false_or]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakP1.ext ?_ ?_ ?_), ?_⟩
    · change (0 : K) * x.u = 0; ring
    · change nakDelta s 1 (fnext r) * x.v + 0 * x.u = 0; simp [nakDelta, Ne.symm hne]
    · change (0 : K) * x.w + 0 * x.v + 0 * x.u = 0; ring
    · rintro rfl
      refine ⟨(⟨0, 1, 0⟩ : NakP1 K m r), fun h => one_ne_zero (α := K) ?_⟩
      have hv : nakDelta (fnext r) (1 : K) (fnext r) * 1 + 0 * 0 = 0 := congrArg NakP1.v h
      simp [nakDelta] at hv

private lemma nakInd_e1_supp (K : Type u) [Field K] (m : ℕ) (idx : Fin 5 × Fin m) (s : Fin m) :
    (∃ x : nakInd K m idx, nakE1 K s • x ≠ 0) ↔
      (idx.1 = 1 ∧ s = idx.2) ∨ (idx.1 = 2 ∧ s = idx.2) ∨ (idx.1 = 3 ∧ s = idx.2) ∨
      (idx.1 = 4 ∧ (s = idx.2 ∨ s = fnext idx.2)) := by
  rcases idx with ⟨t, r⟩
  fin_cases t
  · simp only [nakInd, Fin.isValue, Fin.zero_eta, Fin.reduceEq, false_and, or_self, iff_false,
      not_exists, not_not]
    exact fun x => NakS0.ext (zero_mul x.u)
  · simp only [nakInd, Fin.isValue, Fin.mk_one, true_and, Fin.reduceEq, false_and, or_false]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakS1.ext ?_), ?_⟩
    · change nakDelta s 1 r * x.u = 0; simp [nakDelta, Ne.symm hne]
    · rintro rfl
      refine ⟨(⟨1⟩ : NakS1 K m s), fun h => one_ne_zero (α := K) ?_⟩
      have hu : nakDelta s (1 : K) s * 1 = 0 := congrArg NakS1.u h
      simp [nakDelta] at hu
  · simp only [nakInd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and,
      or_false, false_or]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakP0.ext ?_ ?_), ?_⟩
    · change (0 : K) * x.u = 0; ring
    · change nakDelta s 1 r * x.v + 0 * x.u = 0; simp [nakDelta, Ne.symm hne]
    · rintro rfl
      refine ⟨(⟨0, 1⟩ : NakP0 K m s), fun h => one_ne_zero (α := K) ?_⟩
      have hv : nakDelta s (1 : K) s * 1 + 0 * 0 = 0 := congrArg NakP0.v h
      simp [nakDelta] at hv
  · simp only [nakInd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and,
      or_false, false_or]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakM12.ext ?_ ?_), ?_⟩
    · change nakDelta s 1 r * x.u = 0; simp [nakDelta, Ne.symm hne]
    · change (0 : K) * x.v + 0 * x.u = 0; ring
    · rintro rfl
      refine ⟨(⟨1, 0⟩ : NakM12 K m s), fun h => one_ne_zero (α := K) ?_⟩
      have hu : nakDelta s (1 : K) s * 1 = 0 := congrArg NakM12.u h
      simp [nakDelta] at hu
  · simp only [nakInd, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, false_and, true_and, false_or]
    refine ⟨fun ⟨x, hx⟩ => Classical.byContradiction fun hne => hx (NakP1.ext ?_ ?_ ?_), ?_⟩
    · change nakDelta s 1 r * x.u = 0; simp [nakDelta, show r ≠ s from fun h => hne (Or.inl h.symm)]
    · change (0 : K) * x.v + 0 * x.u = 0; ring
    · change nakDelta s 1 (fnext r) * x.w + 0 * x.v + 0 * x.u = 0
      simp [nakDelta, show fnext r ≠ s from fun h => hne (Or.inr h.symm)]
    · rintro (rfl | rfl)
      · refine ⟨(⟨1, 0, 0⟩ : NakP1 K m s), fun h => one_ne_zero (α := K) ?_⟩
        have hu : nakDelta s (1 : K) s * 1 = 0 := congrArg NakP1.u h
        simp [nakDelta] at hu
      · refine ⟨(⟨0, 0, 1⟩ : NakP1 K m r), fun h => one_ne_zero (α := K) ?_⟩
        have hw : nakDelta (fnext r) (1 : K) (fnext r) * 1 + 0 * 0 + 0 * 0 = 0 :=
          congrArg NakP1.w h
        simp [nakDelta] at hw

private lemma nakInd_pairwise_noniso (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (i j : Fin 5 × Fin m) (hiso : Nonempty (nakInd K m i ≅ nakInd K m j)) : i = j := by
  obtain ⟨e⟩ := hiso
  have he0 : ∀ s : Fin m,
      ((i.1 = 0 ∧ s = i.2) ∨ (i.1 = 2 ∧ s = i.2) ∨
        (i.1 = 3 ∧ s = fnext i.2) ∨ (i.1 = 4 ∧ s = fnext i.2)) ↔
      ((j.1 = 0 ∧ s = j.2) ∨ (j.1 = 2 ∧ s = j.2) ∨
        (j.1 = 3 ∧ s = fnext j.2) ∨ (j.1 = 4 ∧ s = fnext j.2)) := fun s =>
    (nakInd_e0_supp K m i s).symm.trans
      ((smul_ne_zero_iff_of_iso e (nakE0 K s)).trans (nakInd_e0_supp K m j s))
  have he1 : ∀ s : Fin m,
      ((i.1 = 1 ∧ s = i.2) ∨ (i.1 = 2 ∧ s = i.2) ∨ (i.1 = 3 ∧ s = i.2) ∨
        (i.1 = 4 ∧ (s = i.2 ∨ s = fnext i.2))) ↔
      ((j.1 = 1 ∧ s = j.2) ∨ (j.1 = 2 ∧ s = j.2) ∨ (j.1 = 3 ∧ s = j.2) ∨
        (j.1 = 4 ∧ (s = j.2 ∨ s = fnext j.2))) := fun s =>
    (nakInd_e1_supp K m i s).symm.trans
      ((smul_ne_zero_iff_of_iso e (nakE1 K s)).trans (nakInd_e1_supp K m j s))
  rcases i with ⟨ti, ri⟩
  rcases j with ⟨tj, rj⟩
  have hni : fnext ri ≠ ri := fnext_ne_self hm ri
  have hnj : fnext rj ≠ rj := fnext_ne_self hm rj
  have hfn_inj : ∀ a b : Fin m, fnext a = fnext b → a = b := fun a b hab => by
    have h1 := he0 (fnext a)
    have _ := h1
    apply Fin.ext
    have hv : (a.1 + 1) % m = (b.1 + 1) % m := congrArg Fin.val hab
    by_cases ha : a.1 + 1 < m <;> by_cases hb : b.1 + 1 < m
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = m by omega, Nat.mod_self] at hv; omega
    · rw [show a.1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
    · omega
  have hpair : ti = tj ∧ ri = rj := by
    fin_cases ti <;> fin_cases tj
    all_goals simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, true_and, false_and, or_false, false_or, or_self] at he0 he1
    · exact ⟨rfl, (he0 ri).mp rfl⟩
    · exact False.elim ((he0 ri).mp rfl)
    · exact False.elim ((he1 rj).mpr rfl)
    · exact False.elim ((he1 rj).mpr rfl)
    · exact False.elim ((he1 rj).mpr (Or.inl rfl))
    · exact False.elim ((he0 rj).mpr rfl)
    · exact ⟨rfl, (he1 ri).mp rfl⟩
    · exact False.elim ((he0 rj).mpr rfl)
    · exact False.elim ((he0 (fnext rj)).mpr rfl)
    · exact False.elim ((he0 (fnext rj)).mpr rfl)
    · exact False.elim ((he1 ri).mp rfl)
    · exact False.elim ((he0 ri).mp rfl)
    · exact ⟨rfl, (he0 ri).mp rfl⟩
    · exact False.elim (hnj (((he1 ri).mp rfl) ▸ ((he0 ri).mp rfl)).symm)
    · exact False.elim (hnj (((he1 (fnext rj)).mpr (Or.inr rfl)).trans
        ((he1 rj).mpr (Or.inl rfl)).symm))
    · exact False.elim ((he1 ri).mp rfl)
    · exact False.elim ((he0 (fnext ri)).mp rfl)
    · exact False.elim (hni (((he1 rj).mpr rfl) ▸ ((he0 rj).mpr rfl)).symm)
    · exact ⟨rfl, (he1 ri).mp rfl⟩
    · exact False.elim (hnj (((he1 (fnext rj)).mpr (Or.inr rfl)).trans
        ((he1 rj).mpr (Or.inl rfl)).symm))
    · exact False.elim ((he1 ri).mp (Or.inl rfl))
    · exact False.elim ((he0 (fnext ri)).mp rfl)
    · exact False.elim (hni (((he1 (fnext ri)).mp (Or.inr rfl)).trans
        ((he1 ri).mp (Or.inl rfl)).symm))
    · exact False.elim (hni (((he1 (fnext ri)).mp (Or.inr rfl)).trans
        ((he1 ri).mp (Or.inl rfl)).symm))
    · exact ⟨rfl, fnext_injective ((he0 (fnext ri)).mp rfl)⟩
  exact Prod.ext hpair.1 hpair.2

/-- Helper to check `NakAlg K m`-linearity by checking scalar action and the five path generators.
-/
private lemma nak_map_smul_of_basis {K : Type u} [Field K] {m : ℕ}
    {M N : Type u} [AddCommGroup M] [Module (NakAlg K m) M]
    [AddCommGroup N] [Module (NakAlg K m) N]
    (f : M →+ N)
    (hK : ∀ (c : K) (x : M), f (algebraMap K (NakAlg K m) c • x) =
      algebraMap K (NakAlg K m) c • f x)
    (hE0 : ∀ (r : Fin m) (x : M), f (nakE0 K r • x) = nakE0 K r • f x)
    (hE1 : ∀ (r : Fin m) (x : M), f (nakE1 K r • x) = nakE1 K r • f x)
    (hA0 : ∀ (r : Fin m) (x : M), f (nakA0 K r • x) = nakA0 K r • f x)
    (hA1 : ∀ (r : Fin m) (x : M), f (nakA1 K r • x) = nakA1 K r • f x)
    (hP : ∀ (r : Fin m) (x : M), f (nakP K r • x) = nakP K r • f x)
    (a : NakAlg K m) (x : M) : f (a • x) = a • f x := by
  have hsum : ∀ (g : Fin m → K) (u : Fin m → NakAlg K m),
      (∀ r : Fin m, f (u r • x) = u r • f x) →
      f ((∑ r : Fin m, g r • u r) • x) = (∑ r : Fin m, g r • u r) • f x := by
    intro g u hu
    rw [Finset.sum_smul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Algebra.smul_def, mul_smul, hK, hu r, ← mul_smul]
  conv_lhs => rw [nak_decomp a]
  conv_rhs => rw [nak_decomp a]
  simp only [add_smul, map_add]
  rw [hsum a.e0 (fun r => nakE0 K r) (fun r => hE0 r x),
    hsum a.e1 (fun r => nakE1 K r) (fun r => hE1 r x),
    hsum a.a0 (fun r => nakA0 K r) (fun r => hA0 r x),
    hsum a.a1 (fun r => nakA1 K r) (fun r => hA1 r x),
    hsum a.p (fun r => nakP K r) (fun r => hP r x)]

/-- Underlying `K`-module structure via `algebraMap` for applying `exists_dual_eq_one`. -/
private lemma exists_K_dual_one {K A : Type u} [Field K] [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) {w : M} (hw : w ≠ 0) :
    ∃ φ : M →+ K, φ w = 1 ∧ ∀ (c : K) (x : M), φ (algebraMap K A c • x) = c * φ x := by
  have hw' : (⟨w⟩ : KView K M) ≠ 0 := fun h => hw (congrArg (KView.val (K := K) (M := M)) h)
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := KView K M) hw'
  refine ⟨{ toFun := fun x => ψ ⟨x⟩
            map_zero' := ψ.map_zero
            map_add' := fun x y => ψ.map_add ⟨x⟩ ⟨y⟩ },
    hψ, fun c x => ψ.map_smul c ⟨x⟩⟩

/-- Complete basis multiplication identities in `NakAlg K m` used for retract projections. -/
private lemma nak_right_mul {K : Type u} [Field K] {m : ℕ} (a : NakAlg K m) (r : Fin m) :
    a * nakE0 K r = a.e0 r • nakE0 K r + a.a0 r • nakA0 K r ∧
    a * nakE1 K r = a.e1 r • nakE1 K r + a.a1 r • nakA1 K r + a.p r • nakP K r ∧
    a * nakA0 K r = a.e1 r • nakA0 K r ∧
    a * nakA1 K r = a.e0 (fnext r) • nakA1 K r + a.a0 (fnext r) • nakP K r ∧
    a * nakP K r = a.e1 (fnext r) • nakP K r := by
  have hd : ∀ (c : K) (s : Fin m), c * nakDelta r (1 : K) s = c * nakDelta r 1 s := fun _ _ => rfl
  have hdc : ∀ (f : Fin m → K) (s : Fin m), f s * nakDelta r (1 : K) s =
      f r * nakDelta r (1 : K) s := fun f s => by by_cases h : s = r <;> simp [nakDelta, h]
  have hdf : ∀ (f : Fin m → K) (s : Fin m), f (fnext s) * nakDelta r (1 : K) s =
      f (fnext r) * nakDelta r (1 : K) s := fun f s => by by_cases h : s = r <;> simp [nakDelta, h]
  have _ := hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply NakAlg.ext <;> funext s <;>
    simp only [nak_mul_def, nak_add_def, nak_smulK_def, nakE0, nakE1, nakA0, nakA1, nakP,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, zero_add,
      hdc, hdf]

private lemma nak_left_mul {K : Type u} [Field K] {m : ℕ} (a : NakAlg K m) (r : Fin m) :
    nakE0 K r * a = a.e0 r • nakE0 K r + a.a1 (fprev r) • nakA1 K (fprev r) ∧
    nakE1 K r * a = a.e1 r • nakE1 K r + a.a0 r • nakA0 K r + a.p (fprev r) • nakP K (fprev r) ∧
    nakA0 K r * a = a.e0 r • nakA0 K r + a.a1 (fprev r) • nakP K (fprev r) ∧
    nakA1 K r * a = a.e1 r • nakA1 K r ∧
    nakP K r * a = a.e1 r • nakP K r := by
  have hdc : ∀ (f : Fin m → K) (s : Fin m), nakDelta r (1 : K) s * f s =
      f r * nakDelta r (1 : K) s := fun f s => by
    by_cases h : s = r <;> simp [nakDelta, h, mul_comm]
  have hdf : ∀ (f : Fin m → K) (s : Fin m), nakDelta r (1 : K) (fnext s) * f s =
      f (fprev r) * nakDelta (fprev r) (1 : K) s := fun f s => by
    by_cases h : s = fprev r
    · subst h; simp [nakDelta, fnext_fprev, mul_comm]
    · have h2 : fnext s ≠ r := fun hf => h (by rw [← hf, fprev_fnext])
      simp [nakDelta, h, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply NakAlg.ext <;> funext s <;>
    simp only [nak_mul_def, nak_add_def, nak_smulK_def, nakE0, nakE1, nakA0, nakA1, nakP,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_mul, add_zero,
      zero_add, hdc, hdf]

/-- Dimension-free classification of ALL (even a priori infinite-dimensional) indecomposable
left `NakAlg K m`-modules (`m >= 2`): every `Indecomposable M` is isomorphic to one of the
`5m` uniserial modules `nakInd K m idx`. -/
private lemma nakAlg_classify_indecomposable (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m)
    (M : ModuleCat.{u} (NakAlg K m)) (hM : Indecomposable M) :
    ∃ idx : Fin 5 × Fin m, Nonempty (M ≅ nakInd K m idx) := by
  have hmul : ∀ (a b : NakAlg K m) (x : M), a • (b • x) = (a * b) • x :=
    fun a b x => (mul_smul a b x).symm
  have hcs : ∀ (c : K) (b : NakAlg K m) (y : M),
      (c • b) • y = algebraMap K (NakAlg K m) c • (b • y) := fun c b y => by
    rw [Algebra.smul_def, mul_smul]
  have hcomm : ∀ (b : NakAlg K m) (c : K) (y : M),
      b • (algebraMap K (NakAlg K m) c • y) = algebraMap K (NakAlg K m) c • (b • y) :=
    fun b c y => by rw [hmul, ← Algebra.commutes, mul_smul]
  -- Case 1: some length-2 path `nakP K r` acts nontrivially -> retract `NakP1 K m r`.
  by_cases h1 : ∃ (r : Fin m) (u₀ : M), nakP K r • u₀ ≠ 0
  · obtain ⟨r, u₀, hu₀⟩ := h1
    have hne : fnext r ≠ r := fnext_ne_self hm r
    have hw : nakP K r • (nakE1 K r • u₀) ≠ 0 := by
      rwa [hmul, (nak_mul_rules K r).2.2.2.2.2.1]
    obtain ⟨φ, hφw, hφK⟩ := exists_K_dual_one (K := K) M hw
    let u : M := nakE1 K r • u₀
    let ι : NakP1 K m r →ₗ[NakAlg K m] M :=
      { toFun := fun z => algebraMap K (NakAlg K m) z.u • u +
          algebraMap K (NakAlg K m) z.v • (nakA1 K r • u) +
          algebraMap K (NakAlg K m) z.w • (nakP K r • u)
        map_add' := fun z₁ z₂ => by
          simp only [show (z₁ + z₂).u = z₁.u + z₂.u from rfl,
            show (z₁ + z₂).v = z₁.v + z₂.v from rfl,
            show (z₁ + z₂).w = z₁.w + z₂.w from rfl, map_add, add_smul]; abel
        map_smul' := fun a z => by
          change algebraMap K (NakAlg K m) (a • z).u • u +
            algebraMap K (NakAlg K m) (a • z).v • (nakA1 K r • u) +
            algebraMap K (NakAlg K m) (a • z).w • (nakP K r • u) =
            a • (algebraMap K (NakAlg K m) z.u • u +
            algebraMap K (NakAlg K m) z.v • (nakA1 K r • u) +
            algebraMap K (NakAlg K m) z.w • (nakP K r • u))
          have mc : ∀ (p q : K) (y : M),
            algebraMap K (NakAlg K m) p • (algebraMap K (NakAlg K m) q • y) =
            algebraMap K (NakAlg K m) (q * p) • y := fun p q y => by rw [← mul_smul, ← map_mul,
            mul_comm]
          dsimp only [u]; rw [nakP1_smul]
          simp only [smul_add, hcomm]
          simp only [show ∀ x : M, a • (nakE1 K r • x) = (a * nakE1 K r) • x from hmul a _,
            show ∀ x : M, a • (nakA1 K r • x) = (a * nakA1 K r) • x from hmul a _, show ∀ x : M,
            a • (nakP K r • x) = (a * nakP K r) • x from hmul a _, (nak_right_mul a r).2.1,
            (nak_right_mul a r).2.2.2.1, (nak_right_mul a r).2.2.2.2, add_smul, hcs, smul_add, mc,
            map_add, show nakA1 K r • (nakE1 K r • u₀) = nakA1 K r • u₀ by rw [hmul,
            (nak_mul_rules K r).2.2.1], show nakP K r • (nakE1 K r • u₀) =
            nakP K r • u₀ by rw [hmul, (nak_mul_rules K r).2.2.2.2.2.1]]; abel }
    let π : M →ₗ[NakAlg K m] NakP1 K m r :=
      { toFun := fun x =>
          ⟨φ (nakP K r • x), φ (nakA0 K (fnext r) • x), φ (nakE1 K (fnext r) • x)⟩
        map_add' := fun x y => NakP1.ext (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
          (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
          (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
        map_smul' := fun a x => by
          rw [RingHom.id_apply, nakP1_smul]
          refine NakP1.ext ?_ ?_ ?_
          · change φ (nakP K r • (a • x)) = _
            rw [hmul, (nak_left_mul a r).2.2.2.2, hcs, hφK]
          · change φ (nakA0 K (fnext r) • (a • x)) = _
            rw [hmul, (nak_left_mul a (fnext r)).2.2.1, fprev_fnext, add_smul, map_add,
              hcs, hcs, hφK, hφK]
          · change φ (nakE1 K (fnext r) • (a • x)) = _
            rw [hmul, (nak_left_mul a (fnext r)).2.1, fprev_fnext, add_smul, add_smul,
              map_add, map_add, hcs, hcs, hcs, hφK, hφK, hφK] }
    refine ⟨(4, r), iso_of_retract_of_indecomposable hM ι π fun z => ?_⟩
    have h100 : π (ι ⟨1, 0, 0⟩) = ⟨1, 0, 0⟩ := by
      have hι1 : ι ⟨1, 0, 0⟩ = u := by
        change algebraMap K (NakAlg K m) 1 • u + algebraMap K (NakAlg K m) 0 • _ +
          algebraMap K (NakAlg K m) 0 • _ = u; simp
      rw [hι1]
      refine NakP1.ext hφw ?_ ?_
      · change φ (nakA0 K (fnext r) • (nakE1 K r • u₀)) = 0
        rw [hmul, (nak_left_mul (nakE1 K r) (fnext r)).2.2.1]
        simp [nakE1, map_zero, zero_smul]
      · change φ (nakE1 K (fnext r) • (nakE1 K r • u₀)) = 0
        rw [hmul, (nak_left_mul (nakE1 K r) (fnext r)).2.1]
        simp [nakE1, nakDelta, hne, map_zero, zero_smul]
    have hz : z = (⟨0, nakDelta r z.u, 0, fun _ => z.v, fun _ => z.w⟩ : NakAlg K m) •
        (⟨1, 0, 0⟩ : NakP1 K m r) := by
      rw [nakP1_smul]; exact NakP1.ext (by simp [nakDelta]) (by simp) (by simp [nakDelta])
    conv_lhs => rw [hz]
    rw [map_smul, map_smul, h100, ← hz]
  have hP0 : ∀ (r : Fin m) (x : M), nakP K r • x = 0 := fun r x =>
    Classical.not_not.mp fun h => h1 ⟨r, x, h⟩
  -- Case 2: `nakP = 0` and some `nakA1 K r` acts nontrivially -> `NakM12 K m r`.
  by_cases h2 : ∃ (r : Fin m) (u₀ : M), nakA1 K r • u₀ ≠ 0
  · obtain ⟨r, u₀, hu₀⟩ := h2
    have hv : nakA1 K r • (nakE1 K r • u₀) ≠ 0 := by
      rwa [hmul, (nak_mul_rules K r).2.2.1]
    obtain ⟨φ, hφv, hφK⟩ := exists_K_dual_one (K := K) M hv
    let u : M := nakE1 K r • u₀
    let ι : NakM12 K m r →ₗ[NakAlg K m] M :=
      { toFun := fun z => algebraMap K (NakAlg K m) z.u • u +
          algebraMap K (NakAlg K m) z.v • (nakA1 K r • u)
        map_add' := fun z₁ z₂ => by
          simp only [show (z₁ + z₂).u = z₁.u + z₂.u from rfl,
            show (z₁ + z₂).v = z₁.v + z₂.v from rfl, map_add, add_smul]; abel
        map_smul' := fun a z => by
          change algebraMap K (NakAlg K m) (a • z).u • u +
            algebraMap K (NakAlg K m) (a • z).v • (nakA1 K r • u) =
            a • (algebraMap K (NakAlg K m) z.u • u +
            algebraMap K (NakAlg K m) z.v • (nakA1 K r • u))
          have mc : ∀ (p q : K) (y : M),
            algebraMap K (NakAlg K m) p • (algebraMap K (NakAlg K m) q • y) =
            algebraMap K (NakAlg K m) (q * p) • y := fun p q y => by rw [← mul_smul, ← map_mul,
            mul_comm]
          dsimp only [u]; rw [nakM12_smul]
          simp only [smul_add, hcomm]
          simp only [show ∀ x : M, a • (nakE1 K r • x) = (a * nakE1 K r) • x from hmul a _,
            show ∀ x : M, a • (nakA1 K r • x) = (a * nakA1 K r) • x from hmul a _,
            (nak_right_mul a r).2.1, (nak_right_mul a r).2.2.2.1, add_smul, hcs, hP0, smul_zero,
            add_zero, smul_add, mc, map_add, show nakA1 K r • (nakE1 K r • u₀) =
            nakA1 K r • u₀ by rw [hmul, (nak_mul_rules K r).2.2.1]]; abel }
    let π : M →ₗ[NakAlg K m] NakM12 K m r :=
      { toFun := fun x => ⟨φ (nakA1 K r • x), φ (nakE0 K (fnext r) • x)⟩
        map_add' := fun x y => NakM12.ext (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
          (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
        map_smul' := fun a x => by
          rw [RingHom.id_apply, nakM12_smul]
          refine NakM12.ext ?_ ?_
          · change φ (nakA1 K r • (a • x)) = _
            rw [hmul, (nak_left_mul a r).2.2.2.1, hcs, hφK]
          · change φ (nakE0 K (fnext r) • (a • x)) = _
            rw [hmul, (nak_left_mul a (fnext r)).1, fprev_fnext, add_smul, map_add,
              hcs, hcs, hφK, hφK] }
    refine ⟨(3, r), iso_of_retract_of_indecomposable hM ι π fun z => ?_⟩
    have h10 : π (ι ⟨1, 0⟩) = ⟨1, 0⟩ := by
      have hι1 : ι ⟨1, 0⟩ = u := by
        change algebraMap K (NakAlg K m) 1 • u + algebraMap K (NakAlg K m) 0 • _ = u; simp
      rw [hι1]
      refine NakM12.ext hφv ?_
      change φ (nakE0 K (fnext r) • (nakE1 K r • u₀)) = 0
      rw [hmul, (nak_left_mul (nakE1 K r) (fnext r)).1]; simp [nakE1, map_zero, zero_smul]
    have hz : z = (⟨0, fun _ => z.u, 0, fun _ => z.v, 0⟩ : NakAlg K m) •
        (⟨1, 0⟩ : NakM12 K m r) := by
      rw [nakM12_smul]; exact NakM12.ext (by simp) (by simp)
    conv_lhs => rw [hz]
    rw [map_smul, map_smul, h10, ← hz]
  have hA10 : ∀ (r : Fin m) (x : M), nakA1 K r • x = 0 := fun r x =>
    Classical.not_not.mp fun h => h2 ⟨r, x, h⟩
  -- Case 3: `nakA1 = nakP = 0` and some `nakA0 K r` acts nontrivially -> `NakP0 K m r`.
  by_cases h3 : ∃ (r : Fin m) (u₀ : M), nakA0 K r • u₀ ≠ 0
  · obtain ⟨r, u₀, hu₀⟩ := h3
    have hv : nakA0 K r • (nakE0 K r • u₀) ≠ 0 := by rwa [hmul, (nak_mul_rules K r).1]
    obtain ⟨φ, hφv, hφK⟩ := exists_K_dual_one (K := K) M hv
    let u : M := nakE0 K r • u₀
    let ι : NakP0 K m r →ₗ[NakAlg K m] M :=
      { toFun := fun z => algebraMap K (NakAlg K m) z.u • u +
          algebraMap K (NakAlg K m) z.v • (nakA0 K r • u)
        map_add' := fun z₁ z₂ => by
          simp only [show (z₁ + z₂).u = z₁.u + z₂.u from rfl,
            show (z₁ + z₂).v = z₁.v + z₂.v from rfl, map_add, add_smul]; abel
        map_smul' := fun a z => by
          change algebraMap K (NakAlg K m) (a • z).u • u +
            algebraMap K (NakAlg K m) (a • z).v • (nakA0 K r • u) =
            a • (algebraMap K (NakAlg K m) z.u • u +
            algebraMap K (NakAlg K m) z.v • (nakA0 K r • u))
          have mc : ∀ (p q : K) (y : M),
            algebraMap K (NakAlg K m) p • (algebraMap K (NakAlg K m) q • y) =
            algebraMap K (NakAlg K m) (q * p) • y := fun p q y => by rw [← mul_smul, ← map_mul,
            mul_comm]
          dsimp only [u]; rw [nakP0_smul]
          simp only [smul_add, hcomm]
          simp only [show ∀ x : M, a • (nakE0 K r • x) = (a * nakE0 K r) • x from hmul a _,
            show ∀ x : M, a • (nakA0 K r • x) = (a * nakA0 K r) • x from hmul a _,
            (nak_right_mul a r).1, (nak_right_mul a r).2.2.1, add_smul, hcs, smul_add, mc, map_add,
            show nakA0 K r • (nakE0 K r • u₀) = nakA0 K r • u₀ by rw [hmul, (nak_mul_rules K r).1]];
            abel }
    let π : M →ₗ[NakAlg K m] NakP0 K m r :=
      { toFun := fun x => ⟨φ (nakA0 K r • x), φ (nakE1 K r • x)⟩
        map_add' := fun x y => NakP0.ext (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
          (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
        map_smul' := fun a x => by
          rw [RingHom.id_apply, nakP0_smul]
          refine NakP0.ext ?_ ?_
          · change φ (nakA0 K r • (a • x)) = _
            rw [hmul, (nak_left_mul a r).2.2.1, add_smul, hcs, hcs, hP0, smul_zero, add_zero, hφK]
          · change φ (nakE1 K r • (a • x)) = _
            rw [hmul, (nak_left_mul a r).2.1, add_smul, add_smul, hcs, hcs, hcs, hP0,
              smul_zero, add_zero, map_add, hφK, hφK] }
    refine ⟨(2, r), iso_of_retract_of_indecomposable hM ι π fun z => ?_⟩
    have h10 : π (ι ⟨1, 0⟩) = ⟨1, 0⟩ := by
      have hι1 : ι ⟨1, 0⟩ = u := by
        change algebraMap K (NakAlg K m) 1 • u + algebraMap K (NakAlg K m) 0 • _ = u; simp
      rw [hι1]
      refine NakP0.ext hφv ?_
      change φ (nakE1 K r • (nakE0 K r • u₀)) = 0
      rw [hmul, (nak_left_mul (nakE0 K r) r).2.1]; simp [nakE0, map_zero, zero_smul]
    have hz : z = (⟨fun _ => z.u, 0, fun _ => z.v, 0, 0⟩ : NakAlg K m) •
        (⟨1, 0⟩ : NakP0 K m r) := by
      rw [nakP0_smul]; exact NakP0.ext (by simp) (by simp)
    conv_lhs => rw [hz]
    rw [map_smul, map_smul, h10, ← hz]
  have hA00 : ∀ (r : Fin m) (x : M), nakA0 K r • x = 0 := fun r x =>
    Classical.not_not.mp fun h => h3 ⟨r, x, h⟩
  -- Case 4: the entire Jacobson radical acts as `0` -> `NakS0 K m r` or `NakS1 K m r`.
  by_cases h4 : ∃ (r : Fin m) (u₀ : M), nakE0 K r • u₀ ≠ 0
  · obtain ⟨r, u₀, hu₀⟩ := h4
    obtain ⟨φ, hφu, hφK⟩ := exists_K_dual_one (K := K) M (w := nakE0 K r • u₀) hu₀
    let ι : NakS0 K m r →ₗ[NakAlg K m] M :=
      { toFun := fun z => algebraMap K (NakAlg K m) z.u • (nakE0 K r • u₀)
        map_add' := fun z₁ z₂ => by
          change algebraMap K (NakAlg K m) (z₁.u + z₂.u) • _ = _; rw [map_add, add_smul]
        map_smul' := fun a z => by
          change algebraMap K (NakAlg K m) (a • z).u • (nakE0 K r • u₀) =
            a • (algebraMap K (NakAlg K m) z.u • (nakE0 K r • u₀))
          change algebraMap K (NakAlg K m) (a.e0 r * z.u) • (nakE0 K r • u₀) = _
          rw [hcomm, hmul a (nakE0 K r), (nak_right_mul a r).1, add_smul, hcs, hcs, hA00,
            smul_zero, add_zero,
            hmul (algebraMap K (NakAlg K m) z.u) (algebraMap K (NakAlg K m) (a.e0 r)),
            ← map_mul, mul_comm (a.e0 r) z.u] }
    let π : M →ₗ[NakAlg K m] NakS0 K m r :=
      { toFun := fun x => ⟨φ (nakE0 K r • x)⟩
        map_add' := fun x y => NakS0.ext (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
        map_smul' := fun a x => NakS0.ext (by
          change φ (nakE0 K r • (a • x)) = a.e0 r * φ (nakE0 K r • x)
          rw [hmul, (nak_left_mul a r).1, add_smul, hcs, hcs, hA10, smul_zero, add_zero, hφK]) }
    refine ⟨(0, r), iso_of_retract_of_indecomposable hM ι π fun z => NakS0.ext ?_⟩
    change φ (nakE0 K r • (algebraMap K (NakAlg K m) z.u • (nakE0 K r • u₀))) = z.u
    rw [hcomm, hφK, hmul, (nak_mul_rules K r).2.2.2.2.2.2.2.2.2.2.1, hφu, mul_one]
  have hE00 : ∀ (r : Fin m) (x : M), nakE0 K r • x = 0 := fun r x =>
    Classical.not_not.mp fun h => h4 ⟨r, x, h⟩
  have h5 : ∃ (r : Fin m) (u₀ : M), nakE1 K r • u₀ ≠ 0 := by
    by_contra hall
    apply hM.1
    rw [IsZero.iff_id_eq_zero]
    ext x
    change x = 0
    rw [← one_smul (NakAlg K m) x, nak_one_eq, add_smul, Finset.sum_smul, Finset.sum_smul,
      Finset.sum_eq_zero (fun r _ => hE00 r x),
      Finset.sum_eq_zero (fun r _ => Classical.not_not.mp fun h => hall ⟨r, x, h⟩), add_zero]
  obtain ⟨r, u₀, hu₀⟩ := h5
  obtain ⟨φ, hφu, hφK⟩ := exists_K_dual_one (K := K) M (w := nakE1 K r • u₀) hu₀
  let ι : NakS1 K m r →ₗ[NakAlg K m] M :=
    { toFun := fun z => algebraMap K (NakAlg K m) z.u • (nakE1 K r • u₀)
      map_add' := fun z₁ z₂ => by
        change algebraMap K (NakAlg K m) (z₁.u + z₂.u) • _ = _; rw [map_add, add_smul]
      map_smul' := fun a z => by
        change algebraMap K (NakAlg K m) (a.e1 r * z.u) • (nakE1 K r • u₀) =
          a • (algebraMap K (NakAlg K m) z.u • (nakE1 K r • u₀))
        rw [hcomm, hmul a (nakE1 K r), (nak_right_mul a r).2.1, add_smul, add_smul,
          hcs, hcs, hcs, hA10, hP0, smul_zero, smul_zero, add_zero, add_zero,
          hmul (algebraMap K (NakAlg K m) z.u) (algebraMap K (NakAlg K m) (a.e1 r)),
          ← map_mul, mul_comm (a.e1 r) z.u] }
  let π : M →ₗ[NakAlg K m] NakS1 K m r :=
    { toFun := fun x => ⟨φ (nakE1 K r • x)⟩
      map_add' := fun x y => NakS1.ext (by change φ _ = φ _ + φ _; rw [smul_add, map_add])
      map_smul' := fun a x => NakS1.ext (by
        change φ (nakE1 K r • (a • x)) = a.e1 r * φ (nakE1 K r • x)
        rw [hmul, (nak_left_mul a r).2.1, add_smul, add_smul, hcs, hcs, hcs, hA00, hP0,
          smul_zero, smul_zero, add_zero, add_zero, hφK]) }
  refine ⟨(1, r), iso_of_retract_of_indecomposable hM ι π fun z => NakS1.ext ?_⟩
  change φ (nakE1 K r • (algebraMap K (NakAlg K m) z.u • (nakE1 K r • u₀))) = z.u
  rw [hcomm, hφK, hmul, (nak_mul_rules K r).2.2.2.2.2.2.2.2.2.2.2, hφu, mul_one]

/-- Every listed uniserial module `nakInd K m idx` (`m >= 2`) is finite-dimensional,
indecomposable, has scalar endomorphisms, vanishing self-`Ext^{>0}`, and `pdim <= 2`. -/
private lemma nakInd_props (K : Type u) [Field K] {m : ℕ} (hm : 2 ≤ m) (idx : Fin 5 × Fin m) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (NakAlg K m))).obj
      (nakInd K m idx)) ∧
    Indecomposable (nakInd K m idx) ∧
    (∀ f : nakInd K m idx ⟶ nakInd K m idx,
      ∃ c : K, ∀ v : nakInd K m idx, f v = algebraMap K (NakAlg K m) c • v) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext (nakInd K m idx) (nakInd K m idx) i)) ∧
    (∀ (Y : ModuleCat.{u} (NakAlg K m)) (i : ℕ), 2 < i →
      Subsingleton (Abelian.Ext (nakInd K m idx) Y i)) := by
  rcases idx with ⟨t, r⟩
  fin_cases t
  · exact ⟨nakS0_finite K m r, indecomposable_of_scalar_end _ (nakS0_scalar_end K m r),
      nakS0_scalar_end K m r, (nakS0_self_ext K hm r).1, (nakS0_self_ext K hm r).2⟩
  · refine ⟨nakS1_finite K m r, indecomposable_of_scalar_end _ (nakS1_scalar_end K m r),
      nakS1_scalar_end K m r, nakS1_self_ext K m r, fun Y i hi => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
    exact nakS1_pdim_le_one K m r Y k
  · refine ⟨nakP0_finite K m r, indecomposable_of_scalar_end _ (nakP0_scalar_end K m r),
      nakP0_scalar_end K m r, fun i hi => ?_, fun Y i hi => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
      exact @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (nakP0_projective K m r) k
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
      exact @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (nakP0_projective K m r) k
  · exact ⟨nakM12_finite K m r, indecomposable_of_scalar_end _ (nakM12_scalar_end K m r),
      nakM12_scalar_end K m r, (nakM12_self_ext K hm r).1, (nakM12_self_ext K hm r).2⟩
  · refine ⟨nakP1_finite K m r, indecomposable_of_scalar_end _ (nakP1_scalar_end K hm r),
      nakP1_scalar_end K hm r, fun i hi => ?_, fun Y i hi => ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
      exact @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (nakP1_projective K m r) k
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
      exact @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (nakP1_projective K m r) k

/-- The rank-`1` nonzero non-isomorphism `NakP1 K m (fnext s) -> NakP1 K m s`
factoring through `NakS1 K m (fnext s)` and assembling into an `m`-cycle in `ind(NakAlg K m)`. -/
private lemma nakP1_step_hom (K : Type u) [Field K] {m : ℕ} (s : Fin m) :
    ∃ f : ModuleCat.of (NakAlg K m) (NakP1 K m (fnext s)) ⟶
        ModuleCat.of (NakAlg K m) (NakP1 K m s), f ≠ 0 ∧ ¬ IsIso f := by
  let φ : NakP1 K m (fnext s) →ₗ[NakAlg K m] NakP1 K m s :=
    { toFun := fun x => ⟨0, 0, x.u⟩
      map_add' := fun _ _ =>
        NakP1.ext (add_zero 0).symm
        (add_zero 0).symm rfl
      map_smul' := fun a x => by
        apply NakP1.ext
        · change 0 = a.e1 s * 0; ring
        · change 0 = a.e0 (fnext s) * 0 + a.a1 s * 0; ring
        · change a.e1 (fnext s) * x.u =
            a.e1 (fnext s) * x.u + a.a0 (fnext s) * 0 + a.p s * 0; ring }
  refine ⟨ModuleCat.ofHom φ, fun h => ?_, ?_⟩
  · have h1 : (ModuleCat.ofHom φ) (⟨1, 0, 0⟩ : NakP1 K m (fnext s)) = 0 :=
      congrArg (fun q : ModuleCat.of (NakAlg K m) (NakP1 K m (fnext s)) ⟶ ModuleCat.of (NakAlg K m)
        (NakP1 K m s) => q ⟨1, 0, 0⟩) h
    exact one_ne_zero (congrArg NakP1.w h1)
  · exact not_isIso_of_ker_ne_zero (ModuleCat.ofHom φ) (x := (⟨0, 1, 0⟩ : NakP1 K m (fnext s)))
      (fun h => one_ne_zero (congrArg NakP1.v h)) rfl

/-! ## Section 3. The `11`-dimensional strictly triangular gentle counterexample `B(K)` -/

/-- The `11`-dimensional bound quiver `K`-algebra `B(K)` on `5` vertices `0, 1, 2, 3, 4`
with arrows `a : 0 -> 1`, `b : 1 -> 2`, `c : 2 -> 3`, `d : 3 -> 4`, `e : 0 -> 4` modulo the
two quadratic monomial relations `b a = 0` and `d c = 0`, leaving the single nonzero length-`2`
path `cb = c b : 1 -> 3`. -/
private structure TriAlg (K : Type u) : Type u where
  e0 : K
  e1 : K
  e2 : K
  e3 : K
  e4 : K
  a : K
  b : K
  c : K
  d : K
  e : K
  cb : K

private lemma TriAlg.ext {K : Type u} {x y : TriAlg K}
    (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2) (h3 : x.e3 = y.e3)
    (h4 : x.e4 = y.e4) (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hd : x.d = y.d) (he : x.e = y.e) (hcb : x.cb = y.cb) : x = y := by
  cases x; cases y; simp_all

private instance triAlgRing (K : Type u) [Field K] : Ring (TriAlg K) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  one := ⟨1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0⟩
  add x y := ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.e3 + y.e3, x.e4 + y.e4,
    x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.cb + y.cb⟩
  neg x := ⟨-x.e0, -x.e1, -x.e2, -x.e3, -x.e4, -x.a, -x.b, -x.c, -x.d, -x.e, -x.cb⟩
  sub x y := ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.e3 - y.e3, x.e4 - y.e4,
    x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d, x.e - y.e, x.cb - y.cb⟩
  nsmul n x := ⟨n • x.e0, n • x.e1, n • x.e2, n • x.e3, n • x.e4,
    n • x.a, n • x.b, n • x.c, n • x.d, n • x.e, n • x.cb⟩
  zsmul n x := ⟨n • x.e0, n • x.e1, n • x.e2, n • x.e3, n • x.e4,
    n • x.a, n • x.b, n • x.c, n • x.d, n • x.e, n • x.cb⟩
  natCast n := ⟨n, n, n, n, n, 0, 0, 0, 0, 0, 0⟩
  intCast n := ⟨n, n, n, n, n, 0, 0, 0, 0, 0, 0⟩
  mul x y :=
    { e0 := x.e0 * y.e0
      e1 := x.e1 * y.e1
      e2 := x.e2 * y.e2
      e3 := x.e3 * y.e3
      e4 := x.e4 * y.e4
      a := x.e1 * y.a + x.a * y.e0
      b := x.e2 * y.b + x.b * y.e1
      c := x.e3 * y.c + x.c * y.e2
      d := x.e4 * y.d + x.d * y.e3
      e := x.e4 * y.e + x.e * y.e0
      cb := x.e3 * y.cb + x.c * y.b + x.cb * y.e1 }
  add_assoc _ _ _ := by apply TriAlg.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply TriAlg.ext <;> exact zero_add _
  add_zero _ := by apply TriAlg.ext <;> exact add_zero _
  add_comm _ _ := by apply TriAlg.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply TriAlg.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply TriAlg.ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply TriAlg.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply TriAlg.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply TriAlg.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply TriAlg.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply TriAlg.ext <;> exact SubNegMonoid.zsmul_neg' n _
  natCast_zero := by apply TriAlg.ext <;> first | exact Nat.cast_zero | rfl
  natCast_succ n := by
    apply TriAlg.ext <;> first | exact Nat.cast_succ n | exact (add_zero 0).symm
  intCast_ofNat n := by apply TriAlg.ext <;> first | exact Int.cast_natCast n | rfl
  intCast_negSucc n := by
    apply TriAlg.ext <;> first | exact Int.cast_negSucc n | exact neg_zero.symm
  mul_assoc x y z := TriAlg.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
    (mul_assoc _ _ _) (mul_assoc _ _ _)
    (by change (x.e1 * y.e1) * z.a + (x.e1 * y.a + x.a * y.e0) * z.e0 =
          x.e1 * (y.e1 * z.a + y.a * z.e0) + x.a * (y.e0 * z.e0); try ring)
    (by change (x.e2 * y.e2) * z.b + (x.e2 * y.b + x.b * y.e1) * z.e1 =
          x.e2 * (y.e2 * z.b + y.b * z.e1) + x.b * (y.e1 * z.e1); try ring)
    (by change (x.e3 * y.e3) * z.c + (x.e3 * y.c + x.c * y.e2) * z.e2 =
          x.e3 * (y.e3 * z.c + y.c * z.e2) + x.c * (y.e2 * z.e2); try ring)
    (by change (x.e4 * y.e4) * z.d + (x.e4 * y.d + x.d * y.e3) * z.e3 =
          x.e4 * (y.e4 * z.d + y.d * z.e3) + x.d * (y.e3 * z.e3); try ring)
    (by change (x.e4 * y.e4) * z.e + (x.e4 * y.e + x.e * y.e0) * z.e0 =
          x.e4 * (y.e4 * z.e + y.e * z.e0) + x.e * (y.e0 * z.e0); try ring)
    (by change (x.e3 * y.e3) * z.cb + (x.e3 * y.c + x.c * y.e2) * z.b +
          (x.e3 * y.cb + x.c * y.b + x.cb * y.e1) * z.e1 =
          x.e3 * (y.e3 * z.cb + y.c * z.b + y.cb * z.e1) +
          x.c * (y.e2 * z.b + y.b * z.e1) + x.cb * (y.e1 * z.e1); try ring)
  one_mul x := TriAlg.ext (one_mul _) (one_mul _) (one_mul _) (one_mul _) (one_mul _)
    (by change 1 * x.a + 0 * x.e0 = x.a; try ring) (by change 1 * x.b + 0 * x.e1 = x.b; try ring)
    (by change 1 * x.c + 0 * x.e2 = x.c; try ring) (by change 1 * x.d + 0 * x.e3 = x.d; try ring)
    (by change 1 * x.e + 0 * x.e0 = x.e; try ring)
    (by change 1 * x.cb + 0 * x.b + 0 * x.e1 = x.cb; try ring)
  mul_one x := TriAlg.ext (mul_one _) (mul_one _) (mul_one _) (mul_one _) (mul_one _)
    (by change x.e1 * 0 + x.a * 1 = x.a; try ring) (by change x.e2 * 0 + x.b * 1 = x.b; try ring)
    (by change x.e3 * 0 + x.c * 1 = x.c; try ring) (by change x.e4 * 0 + x.d * 1 = x.d; try ring)
    (by change x.e4 * 0 + x.e * 1 = x.e; try ring)
    (by change x.e3 * 0 + x.c * 0 + x.cb * 1 = x.cb; try ring)
  left_distrib x y z := TriAlg.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
    (mul_add _ _ _) (mul_add _ _ _)
    (by change x.e1 * (y.a + z.a) + x.a * (y.e0 + z.e0) =
          (x.e1 * y.a + x.a * y.e0) + (x.e1 * z.a + x.a * z.e0); try ring)
    (by change x.e2 * (y.b + z.b) + x.b * (y.e1 + z.e1) =
          (x.e2 * y.b + x.b * y.e1) + (x.e2 * z.b + x.b * z.e1); try ring)
    (by change x.e3 * (y.c + z.c) + x.c * (y.e2 + z.e2) =
          (x.e3 * y.c + x.c * y.e2) + (x.e3 * z.c + x.c * z.e2); try ring)
    (by change x.e4 * (y.d + z.d) + x.d * (y.e3 + z.e3) =
          (x.e4 * y.d + x.d * y.e3) + (x.e4 * z.d + x.d * z.e3); try ring)
    (by change x.e4 * (y.e + z.e) + x.e * (y.e0 + z.e0) =
          (x.e4 * y.e + x.e * y.e0) + (x.e4 * z.e + x.e * z.e0); try ring)
    (by change x.e3 * (y.cb + z.cb) + x.c * (y.b + z.b) + x.cb * (y.e1 + z.e1) =
          (x.e3 * y.cb + x.c * y.b + x.cb * y.e1) + (x.e3 * z.cb + x.c * z.b + x.cb * z.e1);
            try ring)
  right_distrib x y z := TriAlg.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
    (add_mul _ _ _) (add_mul _ _ _)
    (by change (x.e1 + y.e1) * z.a + (x.a + y.a) * z.e0 =
          (x.e1 * z.a + x.a * z.e0) + (y.e1 * z.a + y.a * z.e0); try ring)
    (by change (x.e2 + y.e2) * z.b + (x.b + y.b) * z.e1 =
          (x.e2 * z.b + x.b * z.e1) + (y.e2 * z.b + y.b * z.e1); try ring)
    (by change (x.e3 + y.e3) * z.c + (x.c + y.c) * z.e2 =
          (x.e3 * z.c + x.c * z.e2) + (y.e3 * z.c + y.c * z.e2); try ring)
    (by change (x.e4 + y.e4) * z.d + (x.d + y.d) * z.e3 =
          (x.e4 * z.d + x.d * z.e3) + (y.e4 * z.d + y.d * z.e3); try ring)
    (by change (x.e4 + y.e4) * z.e + (x.e + y.e) * z.e0 =
          (x.e4 * z.e + x.e * z.e0) + (y.e4 * z.e + y.e * z.e0); try ring)
    (by change (x.e3 + y.e3) * z.cb + (x.c + y.c) * z.b + (x.cb + y.cb) * z.e1 =
          (x.e3 * z.cb + x.c * z.b + x.cb * z.e1) + (y.e3 * z.cb + y.c * z.b + y.cb * z.e1);
            try ring)
  zero_mul x := TriAlg.ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
    (by change 0 * x.a + 0 * x.e0 = 0; try ring) (by change 0 * x.b + 0 * x.e1 = 0; try ring)
    (by change 0 * x.c + 0 * x.e2 = 0; try ring) (by change 0 * x.d + 0 * x.e3 = 0; try ring)
    (by change 0 * x.e + 0 * x.e0 = 0; try ring)
      (by change 0 * x.cb + 0 * x.b + 0 * x.e1 = 0; try ring)
  mul_zero x := TriAlg.ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)
    (by change x.e1 * 0 + x.a * 0 = 0; try ring) (by change x.e2 * 0 + x.b * 0 = 0; try ring)
    (by change x.e3 * 0 + x.c * 0 = 0; try ring) (by change x.e4 * 0 + x.d * 0 = 0; try ring)
    (by change x.e4 * 0 + x.e * 0 = 0; try ring)
      (by change x.e3 * 0 + x.c * 0 + x.cb * 0 = 0; try ring)

private instance triAlgModuleK (K : Type u) [Field K] : Module K (TriAlg K) where
  smul r x := ⟨r * x.e0, r * x.e1, r * x.e2, r * x.e3, r * x.e4,
    r * x.a, r * x.b, r * x.c, r * x.d, r * x.e, r * x.cb⟩
  one_smul _ := by apply TriAlg.ext <;> exact one_mul _
  mul_smul a b _ := by apply TriAlg.ext <;> exact mul_assoc a b _
  smul_add r _ _ := by apply TriAlg.ext <;> exact mul_add r _ _
  smul_zero r := by apply TriAlg.ext <;> exact mul_zero r
  add_smul a b _ := by apply TriAlg.ext <;> exact add_mul a b _
  zero_smul _ := by apply TriAlg.ext <;> exact zero_mul _

private instance triAlgAlgebra (K : Type u) [Field K] : Algebra K (TriAlg K) :=
  Algebra.ofModule'
    (fun r x => by
      apply TriAlg.ext <;> first
        | (change (r * 1) * _ = r * _; try ring)
        | (change (r * 1) * _ + (r * 0) * _ = r * _; try ring)
        | (change (r * 1) * _ + (r * 0) * _ + (r * 0) * _ = r * _; try ring))
    (fun r x => by
      apply TriAlg.ext <;> first
        | (change _ * (r * 1) = r * _; try ring)
        | (change _ * (r * 0) + _ * (r * 1) = r * _; try ring)
        | (change _ * (r * 0) + _ * (r * 0) + _ * (r * 1) = r * _; try ring))

private lemma triAlg_finrank (K : Type u) [Field K] :
    Module.finrank K (TriAlg K) = 11 ∧ Module.Finite K (TriAlg K) := by
  let e : TriAlg K ≃ₗ[K] (Fin 11 → K) :=
    { toFun := fun x i => match i with
        | 0 => x.e0 | 1 => x.e1 | 2 => x.e2 | 3 => x.e3 | 4 => x.e4
        | 5 => x.a | 6 => x.b | 7 => x.c | 8 => x.d | 9 => x.e | 10 => x.cb
      invFun := fun f =>
        ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10⟩
      left_inv := fun _ => by apply TriAlg.ext <;> rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by funext i; fin_cases i <;> rfl }
  simpa only [Fintype.card_fin] using finrank_of_linearEquiv_pi e

/-- Standard basis elements of `TriAlg K`. -/
private def triIdem (K : Type u) [Field K] (i : Fin 5) : TriAlg K :=
  match i with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

private def triA (K : Type u) [Field K] : TriAlg K := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
private def triB (K : Type u) [Field K] : TriAlg K := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
private def triC (K : Type u) [Field K] : TriAlg K := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
private def triD (K : Type u) [Field K] : TriAlg K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
private def triE (K : Type u) [Field K] : TriAlg K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
private def triCB (K : Type u) [Field K] : TriAlg K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

private lemma tri_m_e0 {K : Type u} [Field K] (x y : TriAlg K) : (x * y).e0 = x.e0 * y.e0 := rfl
private lemma tri_m_e1 {K : Type u} [Field K] (x y : TriAlg K) : (x * y).e1 = x.e1 * y.e1 := rfl
private lemma tri_m_e2 {K : Type u} [Field K] (x y : TriAlg K) : (x * y).e2 = x.e2 * y.e2 := rfl
private lemma tri_m_e3 {K : Type u} [Field K] (x y : TriAlg K) : (x * y).e3 = x.e3 * y.e3 := rfl
private lemma tri_m_e4 {K : Type u} [Field K] (x y : TriAlg K) : (x * y).e4 = x.e4 * y.e4 := rfl
private lemma tri_m_a {K : Type u} [Field K] (x y : TriAlg K) :
    (x * y).a = x.e1 * y.a + x.a * y.e0 := rfl
private lemma tri_m_b {K : Type u} [Field K] (x y : TriAlg K) :
    (x * y).b = x.e2 * y.b + x.b * y.e1 := rfl
private lemma tri_m_c {K : Type u} [Field K] (x y : TriAlg K) :
    (x * y).c = x.e3 * y.c + x.c * y.e2 := rfl
private lemma tri_m_d {K : Type u} [Field K] (x y : TriAlg K) :
    (x * y).d = x.e4 * y.d + x.d * y.e3 := rfl
private lemma tri_m_e {K : Type u} [Field K] (x y : TriAlg K) :
    (x * y).e = x.e4 * y.e + x.e * y.e0 := rfl
private lemma tri_m_cb {K : Type u} [Field K] (x y : TriAlg K) :
    (x * y).cb = x.e3 * y.cb + x.c * y.b + x.cb * y.e1 := rfl

private lemma tri_mul_eq {K : Type u} [Field K] (x y : TriAlg K) :
    x * y = ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2, x.e3 * y.e3, x.e4 * y.e4,
      x.e1 * y.a + x.a * y.e0, x.e2 * y.b + x.b * y.e1, x.e3 * y.c + x.c * y.e2,
      x.e4 * y.d + x.d * y.e3, x.e4 * y.e + x.e * y.e0,
      x.e3 * y.cb + x.c * y.b + x.cb * y.e1⟩ := rfl
private lemma tri_add_eq {K : Type u} [Field K] (x y : TriAlg K) :
    x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.e3 + y.e3, x.e4 + y.e4,
      x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.cb + y.cb⟩ := rfl
private lemma tri_zero_eq {K : Type u} [Field K] :
    (0 : TriAlg K) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma tri_smul_self {K : Type u} [Field K] (x y : TriAlg K) : x • y = x * y := rfl
private lemma tri_one_def {K : Type u} [Field K] :
    (1 : TriAlg K) = ⟨1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0⟩ := rfl

private lemma tri_algebraMap (K : Type u) [Field K] (r : K) :
    algebraMap K (TriAlg K) r = ⟨r, r, r, r, r, 0, 0, 0, 0, 0, 0⟩ := by
  change r • (1 : TriAlg K) = _
  apply TriAlg.ext <;> first | exact mul_one r | exact mul_zero r

/-- `TriAlg K` is connected and strictly triangular with respect to `triIdem K : Fin 5 -> TriAlg K`.
-/
private lemma triAlg_connected (K : Type u) [Field K] :
    Nontrivial (TriAlg K) ∧
      ∀ z : TriAlg K, (∀ x : TriAlg K, z * x = x * z) → z * z = z → z = 0 ∨ z = 1 := by
  refine ⟨⟨0, 1, fun h => zero_ne_one (congrArg TriAlg.e0 h)⟩, fun z hc hid => ?_⟩
  have hza : z.a = 0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.a (hc (triIdem K 0))
  have hzb : z.b = 0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.b (hc (triIdem K 1))
  have hzc : z.c = 0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.c (hc (triIdem K 2))
  have hzd : z.d = 0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.d (hc (triIdem K 3))
  have hze : z.e = 0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.e (hc (triIdem K 0))
  have hzcb : z.cb = 0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.cb (hc (triIdem K 1))
  have h10 : z.e1 = z.e0 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.a (hc (triA K))
  have h21 : z.e2 = z.e1 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.b (hc (triB K))
  have h32 : z.e3 = z.e2 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.c (hc (triC K))
  have h43 : z.e4 = z.e3 := by
    simpa [tri_mul_eq, triIdem, triA, triB, triC, triD] using congrArg TriAlg.d (hc (triD K))
  have h00 : z.e0 * z.e0 = z.e0 := congrArg TriAlg.e0 hid
  rcases mul_eq_zero.mp (show (z.e0 - 1) * z.e0 = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact h00) with h1 | h0
  · right
    have he0 : z.e0 = 1 := sub_eq_zero.mp h1
    apply TriAlg.ext <;> simp [tri_one_def, h10, h21, h32, h43, he0, hza, hzb, hzc, hzd, hze, hzcb]
  · left
    apply TriAlg.ext <;> simp [tri_zero_eq, h10, h21, h32, h43, h0, hza, hzb, hzc, hzd, hze, hzcb]

private lemma triAlg_strictly_triangular (K : Type u) [Field K] :
    (∑ i : Fin 5, triIdem K i) = 1 ∧
    (∀ i : Fin 5, triIdem K i ≠ 0) ∧
    (∀ i : Fin 5, triIdem K i * triIdem K i = triIdem K i) ∧
    (∀ i j : Fin 5, i ≠ j → triIdem K i * triIdem K j = 0) ∧
    (∀ (i : Fin 5) (x : TriAlg K),
      ∃ r : K, triIdem K i * x * triIdem K i = algebraMap K (TriAlg K) r * triIdem K i) ∧
    (∀ i j : Fin 5, j < i → ∀ x : TriAlg K, triIdem K j * x * triIdem K i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply TriAlg.ext <;> simp [Fin.sum_univ_five, triIdem, tri_add_eq, tri_one_def]
  · intro i h
    fin_cases i
    · exact one_ne_zero (α := K) (by simpa [triIdem, tri_zero_eq] using congrArg TriAlg.e0 h)
    · exact one_ne_zero (α := K) (by simpa [triIdem, tri_zero_eq] using congrArg TriAlg.e1 h)
    · exact one_ne_zero (α := K) (by simpa [triIdem, tri_zero_eq] using congrArg TriAlg.e2 h)
    · exact one_ne_zero (α := K) (by simpa [triIdem, tri_zero_eq] using congrArg TriAlg.e3 h)
    · exact one_ne_zero (α := K) (by simpa [triIdem, tri_zero_eq] using congrArg TriAlg.e4 h)
  · intro i; fin_cases i <;> apply TriAlg.ext <;> simp [triIdem, tri_mul_eq]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | (simp only [triIdem, tri_mul_eq, tri_zero_eq, mul_zero,
        zero_mul, add_zero])
  · intro i x
    fin_cases i
    · exact ⟨x.e0, by apply TriAlg.ext <;> simp [triIdem, tri_algebraMap,
      tri_mul_eq]⟩
    · exact ⟨x.e1, by apply TriAlg.ext <;> simp [triIdem, tri_algebraMap,
      tri_mul_eq]⟩
    · exact ⟨x.e2, by apply TriAlg.ext <;> simp [triIdem, tri_algebraMap,
      tri_mul_eq]⟩
    · exact ⟨x.e3, by apply TriAlg.ext <;> simp [triIdem, tri_algebraMap,
      tri_mul_eq]⟩
    · exact ⟨x.e4, by apply TriAlg.ext <;> simp [triIdem, tri_algebraMap,
      tri_mul_eq]⟩
  · intro i j hji x
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hji <;>
      first | omega | (simp only [triIdem, tri_mul_eq, tri_zero_eq, mul_zero, zero_mul, one_mul,
        mul_one, add_zero])

/-- Multiplicity-free string-module configuration over `TriAlg K`. -/
private structure TriCfg : Type where
  s0 : Bool
  s1 : Bool
  s2 : Bool
  s3 : Bool
  s4 : Bool
  sa : Bool
  sb : Bool
  sc : Bool
  sd : Bool
  se : Bool
  ha : sa = true → s0 = true ∧ s1 = true
  hb : sb = true → s1 = true ∧ s2 = true
  hc : sc = true → s2 = true ∧ s3 = true
  hd : sd = true → s3 = true ∧ s4 = true
  he : se = true → s0 = true ∧ s4 = true
  hba : sa = false ∨ sb = false
  hdc : sc = false ∨ sd = false

private def bmul {K : Type u} [Field K] (b : Bool) (x : K) : K :=
  if b then x else 0

private lemma bmul_zero {K : Type u} [Field K] (b : Bool) : bmul b (0 : K) = 0 := by
  cases b <;> rfl

private structure TriRep (K : Type u) [Field K] (cfg : TriCfg) : Type u where
  v0 : K
  v1 : K
  v2 : K
  v3 : K
  v4 : K
  h0 : cfg.s0 = false → v0 = 0
  h1 : cfg.s1 = false → v1 = 0
  h2 : cfg.s2 = false → v2 = 0
  h3 : cfg.s3 = false → v3 = 0
  h4 : cfg.s4 = false → v4 = 0

private lemma TriRep.ext {K : Type u} [Field K] {cfg : TriCfg} {x y : TriRep K cfg}
    (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2) (h3 : x.v3 = y.v3)
    (h4 : x.v4 = y.v4) : x = y := by
  cases x; cases y; simp_all

private instance triRepAddCommGroup (K : Type u) [Field K] (cfg : TriCfg) :
    AddCommGroup (TriRep K cfg) where
  zero := ⟨0, 0, 0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add x y := ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.v3 + y.v3, x.v4 + y.v4,
    fun h => by rw [x.h0 h, y.h0 h, add_zero], fun h => by rw [x.h1 h, y.h1 h, add_zero],
    fun h => by rw [x.h2 h, y.h2 h, add_zero], fun h => by rw [x.h3 h, y.h3 h, add_zero],
    fun h => by rw [x.h4 h, y.h4 h, add_zero]⟩
  neg x := ⟨-x.v0, -x.v1, -x.v2, -x.v3, -x.v4,
    fun h => by rw [x.h0 h, neg_zero], fun h => by rw [x.h1 h, neg_zero],
    fun h => by rw [x.h2 h, neg_zero], fun h => by rw [x.h3 h, neg_zero],
    fun h => by rw [x.h4 h, neg_zero]⟩
  sub x y := ⟨x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2, x.v3 - y.v3, x.v4 - y.v4,
    fun h => by rw [x.h0 h, y.h0 h, sub_zero], fun h => by rw [x.h1 h, y.h1 h, sub_zero],
    fun h => by rw [x.h2 h, y.h2 h, sub_zero], fun h => by rw [x.h3 h, y.h3 h, sub_zero],
    fun h => by rw [x.h4 h, y.h4 h, sub_zero]⟩
  nsmul n x := ⟨n • x.v0, n • x.v1, n • x.v2, n • x.v3, n • x.v4,
    fun h => by rw [x.h0 h, smul_zero], fun h => by rw [x.h1 h, smul_zero],
    fun h => by rw [x.h2 h, smul_zero], fun h => by rw [x.h3 h, smul_zero],
    fun h => by rw [x.h4 h, smul_zero]⟩
  zsmul n x := ⟨n • x.v0, n • x.v1, n • x.v2, n • x.v3, n • x.v4,
    fun h => by rw [x.h0 h, smul_zero], fun h => by rw [x.h1 h, smul_zero],
    fun h => by rw [x.h2 h, smul_zero], fun h => by rw [x.h3 h, smul_zero],
    fun h => by rw [x.h4 h, smul_zero]⟩
  add_assoc _ _ _ := by apply TriRep.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply TriRep.ext <;> exact zero_add _
  add_zero _ := by apply TriRep.ext <;> exact add_zero _
  add_comm _ _ := by apply TriRep.ext <;> exact add_comm _ _
  neg_add_cancel _ := by apply TriRep.ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply TriRep.ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply TriRep.ext <;> exact zero_nsmul _
  nsmul_succ n _ := by apply TriRep.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply TriRep.ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by apply TriRep.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply TriRep.ext <;> exact SubNegMonoid.zsmul_neg' n _

private instance triRepModule (K : Type u) [Field K] (cfg : TriCfg) :
    Module (TriAlg K) (TriRep K cfg) where
  smul x m :=
    { v0 := bmul cfg.s0 (x.e0 * m.v0)
      v1 := bmul cfg.s1 (x.e1 * m.v1) + bmul cfg.sa (x.a * m.v0)
      v2 := bmul cfg.s2 (x.e2 * m.v2) + bmul cfg.sb (x.b * m.v1)
      v3 := bmul cfg.s3 (x.e3 * m.v3) + bmul cfg.sc (x.c * m.v2) +
        bmul (cfg.sb && cfg.sc) (x.cb * m.v1)
      v4 := bmul cfg.s4 (x.e4 * m.v4) + bmul cfg.sd (x.d * m.v3) + bmul cfg.se (x.e * m.v0)
      h0 := fun h => by simp [bmul, h]
      h1 := fun h => by
        have hsa : cfg.sa = false := by
          cases hs : cfg.sa
          · rfl
          · exact absurd (cfg.ha hs).2 (by simp [h])
        simp [bmul, h, hsa]
      h2 := fun h => by
        have hsb : cfg.sb = false := by
          cases hs : cfg.sb
          · rfl
          · exact absurd (cfg.hb hs).2 (by simp [h])
        simp [bmul, h, hsb]
      h3 := fun h => by
        have hsc : cfg.sc = false := by
          cases hs : cfg.sc
          · rfl
          · exact absurd (cfg.hc hs).2 (by simp [h])
        simp [bmul, h, hsc]
      h4 := fun h => by
        have hsd : cfg.sd = false := by
          cases hs : cfg.sd
          · rfl
          · exact absurd (cfg.hd hs).2 (by simp [h])
        have hse : cfg.se = false := by
          cases hs : cfg.se
          · rfl
          · exact absurd (cfg.he hs).2 (by simp [h])
        simp [bmul, h, hsd, hse] }
  one_smul m := by
    have hb : ∀ (b : Bool) (v : K), (b = false → v = 0) → bmul b (1 * v) = v := by
      intro b v hv; cases b <;> simp [bmul, hv]
    apply TriRep.ext
    · exact hb cfg.s0 m.v0 m.h0
    · change bmul cfg.s1 (1 * m.v1) + bmul cfg.sa (0 * m.v0) = m.v1
      simp only [zero_mul, bmul_zero, add_zero, hb cfg.s1 m.v1 m.h1]
    · change bmul cfg.s2 (1 * m.v2) + bmul cfg.sb (0 * m.v1) = m.v2
      simp only [zero_mul, bmul_zero, add_zero, hb cfg.s2 m.v2 m.h2]
    · change bmul cfg.s3 (1 * m.v3) + bmul cfg.sc (0 * m.v2) +
        bmul (cfg.sb && cfg.sc) (0 * m.v1) = m.v3
      simp only [zero_mul, bmul_zero, add_zero, hb cfg.s3 m.v3 m.h3]
    · change bmul cfg.s4 (1 * m.v4) + bmul cfg.sd (0 * m.v3) + bmul cfg.se (0 * m.v0) = m.v4
      simp only [zero_mul, bmul_zero, add_zero, hb cfg.s4 m.v4 m.h4]
  mul_smul x y m := by
    have ha := cfg.ha; have hb := cfg.hb; have hc := cfg.hc
    have hd := cfg.hd; have he := cfg.he; have hba := cfg.hba; have hdc := cfg.hdc
    apply TriRep.ext
    · change bmul cfg.s0 ((x.e0 * y.e0) * m.v0) = bmul cfg.s0 (x.e0 * bmul cfg.s0 (y.e0 * m.v0))
      cases cfg.s0 <;> simp [bmul, mul_assoc]
    · change bmul cfg.s1 ((x.e1 * y.e1) * m.v1) +
          bmul cfg.sa ((x.e1 * y.a + x.a * y.e0) * m.v0) =
        bmul cfg.s1 (x.e1 * (bmul cfg.s1 (y.e1 * m.v1) + bmul cfg.sa (y.a * m.v0))) +
          bmul cfg.sa (x.a * bmul cfg.s0 (y.e0 * m.v0))
      cases hsa : cfg.sa
      · cases cfg.s1 <;> simp [bmul, mul_assoc]
      · obtain ⟨h0, h1⟩ := ha hsa; simp only [h0, h1, bmul, ↓reduceIte]; ring
    · change bmul cfg.s2 ((x.e2 * y.e2) * m.v2) +
          bmul cfg.sb ((x.e2 * y.b + x.b * y.e1) * m.v1) =
        bmul cfg.s2 (x.e2 * (bmul cfg.s2 (y.e2 * m.v2) + bmul cfg.sb (y.b * m.v1))) +
          bmul cfg.sb (x.b * (bmul cfg.s1 (y.e1 * m.v1) + bmul cfg.sa (y.a * m.v0)))
      cases hsb : cfg.sb
      · cases cfg.s2 <;> simp [bmul, mul_assoc]
      · obtain ⟨h1, h2⟩ := hb hsb
        have hsa : cfg.sa = false := hba.resolve_right (by simp [hsb])
        simp only [h1, h2, hsa, bmul, ↓reduceIte, Bool.false_eq_true]; ring
    · change bmul cfg.s3 ((x.e3 * y.e3) * m.v3) +
          bmul cfg.sc ((x.e3 * y.c + x.c * y.e2) * m.v2) +
          bmul (cfg.sb && cfg.sc) ((x.e3 * y.cb + x.c * y.b + x.cb * y.e1) * m.v1) =
        bmul cfg.s3 (x.e3 * (bmul cfg.s3 (y.e3 * m.v3) + bmul cfg.sc (y.c * m.v2) +
          bmul (cfg.sb && cfg.sc) (y.cb * m.v1))) +
          bmul cfg.sc (x.c * (bmul cfg.s2 (y.e2 * m.v2) + bmul cfg.sb (y.b * m.v1))) +
          bmul (cfg.sb && cfg.sc) (x.cb * (bmul cfg.s1 (y.e1 * m.v1) + bmul cfg.sa (y.a * m.v0)))
      cases hsc : cfg.sc
      · cases cfg.s3 <;> simp [bmul, mul_assoc]
      · obtain ⟨h2, h3⟩ := hc hsc
        cases hsb : cfg.sb
        · simp only [h2, h3, Bool.false_and, bmul, ↓reduceIte, Bool.false_eq_true]; ring
        · obtain ⟨h1, _⟩ := hb hsb
          have hsa : cfg.sa = false := hba.resolve_right (by simp [hsb])
          simp only [h1, h2, h3, hsa, Bool.true_and, bmul, ↓reduceIte, Bool.false_eq_true]; ring
    · change bmul cfg.s4 ((x.e4 * y.e4) * m.v4) +
          bmul cfg.sd ((x.e4 * y.d + x.d * y.e3) * m.v3) +
          bmul cfg.se ((x.e4 * y.e + x.e * y.e0) * m.v0) =
        bmul cfg.s4 (x.e4 * (bmul cfg.s4 (y.e4 * m.v4) + bmul cfg.sd (y.d * m.v3) +
          bmul cfg.se (y.e * m.v0))) +
          bmul cfg.sd (x.d * (bmul cfg.s3 (y.e3 * m.v3) + bmul cfg.sc (y.c * m.v2) +
            bmul (cfg.sb && cfg.sc) (y.cb * m.v1))) +
          bmul cfg.se (x.e * bmul cfg.s0 (y.e0 * m.v0))
      cases hsd : cfg.sd <;> cases hse : cfg.se
      · cases cfg.s4 <;> simp [bmul, mul_assoc]
      · obtain ⟨h0, h4⟩ := he hse
        simp only [h0, h4, bmul, ↓reduceIte, Bool.false_eq_true]; ring
      · obtain ⟨h3, h4⟩ := hd hsd
        have hsc : cfg.sc = false := hdc.resolve_right (by simp [hsd])
        simp only [h3, h4, hsc, Bool.and_false, bmul, ↓reduceIte, Bool.false_eq_true]; ring
      · obtain ⟨h3, h4⟩ := hd hsd
        obtain ⟨h0, _⟩ := he hse
        have hsc : cfg.sc = false := hdc.resolve_right (by simp [hsd])
        simp only [h0, h3, h4, hsc, Bool.and_false, bmul, ↓reduceIte, Bool.false_eq_true]; ring
  smul_zero x := TriRep.ext (by change bmul _ (x.e0 * 0) = 0; rw [mul_zero, bmul_zero])
    (by change bmul _ (x.e1 * 0) + bmul _ (x.a * 0) = 0; simp only [mul_zero, bmul_zero, add_zero])
    (by change bmul _ (x.e2 * 0) + bmul _ (x.b * 0) = 0; simp only [mul_zero, bmul_zero, add_zero])
    (by change bmul _ (x.e3 * 0) + bmul _ (x.c * 0) + bmul _ (x.cb * 0) = 0; simp only [mul_zero,
      bmul_zero, add_zero])
    (by change bmul _ (x.e4 * 0) + bmul _ (x.d * 0) + bmul _ (x.e * 0) = 0; simp only [mul_zero,
      bmul_zero, add_zero])
  smul_add x m₁ m₂ := by
    have hbm : ∀ (b : Bool) (p q : K), bmul b (p + q) = bmul b p + bmul b q := by
      intro b p q; cases b <;> simp [bmul]
    refine TriRep.ext ?_ ?_ ?_ ?_ ?_
    · change bmul cfg.s0 (x.e0 * (m₁.v0 + m₂.v0)) = bmul cfg.s0 (x.e0 * m₁.v0) +
      bmul cfg.s0 (x.e0 * m₂.v0); rw [mul_add, hbm]
    · change bmul _ (x.e1 * (m₁.v1 + m₂.v1)) + bmul _ (x.a * (m₁.v0 + m₂.v0)) = (_ + _) + (_ + _);
      simp only [mul_add, hbm]; ring
    · change bmul _ (x.e2 * (m₁.v2 + m₂.v2)) + bmul _ (x.b * (m₁.v1 + m₂.v1)) = (_ + _) + (_ + _);
      simp only [mul_add, hbm]; ring
    · change bmul _ (x.e3 * (m₁.v3 + m₂.v3)) + bmul _ (x.c * (m₁.v2 + m₂.v2)) +
      bmul _ (x.cb * (m₁.v1 + m₂.v1)) = (_ + _ + _) + (_ + _ + _); simp only [mul_add, hbm]; ring
    · change bmul _ (x.e4 * (m₁.v4 + m₂.v4)) + bmul _ (x.d * (m₁.v3 + m₂.v3)) +
      bmul _ (x.e * (m₁.v0 + m₂.v0)) = (_ + _ + _) + (_ + _ + _); simp only [mul_add, hbm]; ring
  add_smul x y m := by
    have hbm : ∀ (b : Bool) (p q : K), bmul b (p + q) = bmul b p + bmul b q := by
      intro b p q; cases b <;> simp [bmul]
    refine TriRep.ext ?_ ?_ ?_ ?_ ?_
    · change bmul cfg.s0 ((x.e0 + y.e0) * m.v0) = bmul cfg.s0 (x.e0 * m.v0) +
      bmul cfg.s0 (y.e0 * m.v0); rw [add_mul, hbm]
    · change bmul _ ((x.e1 + y.e1) * m.v1) + bmul _ ((x.a + y.a) * m.v0) = (_ + _) + (_ + _);
      simp only [add_mul, hbm]; ring
    · change bmul _ ((x.e2 + y.e2) * m.v2) + bmul _ ((x.b + y.b) * m.v1) = (_ + _) + (_ + _);
      simp only [add_mul, hbm]; ring
    · change bmul _ ((x.e3 + y.e3) * m.v3) + bmul _ ((x.c + y.c) * m.v2) + bmul _ ((x.cb +
      y.cb) * m.v1) = (_ + _ + _) + (_ + _ + _); simp only [add_mul, hbm]; ring
    · change bmul _ ((x.e4 + y.e4) * m.v4) + bmul _ ((x.d + y.d) * m.v3) + bmul _ ((x.e +
      y.e) * m.v0) = (_ + _ + _) + (_ + _ + _); simp only [add_mul, hbm]; ring
  zero_smul m := TriRep.ext (by change bmul _ (0 * m.v0) = 0; rw [zero_mul, bmul_zero])
    (by change bmul _ (0 * m.v1) + bmul _ (0 * m.v0) = 0; simp only [zero_mul, bmul_zero, add_zero])
    (by change bmul _ (0 * m.v2) + bmul _ (0 * m.v1) = 0; simp only [zero_mul, bmul_zero, add_zero])
    (by change bmul _ (0 * m.v3) + bmul _ (0 * m.v2) + bmul _ (0 * m.v1) = 0; simp only [zero_mul,
      bmul_zero, add_zero])
    (by change bmul _ (0 * m.v4) + bmul _ (0 * m.v3) + bmul _ (0 * m.v0) = 0; simp only [zero_mul,
      bmul_zero, add_zero])

/-- Standard coordinate vectors of `TriRep K cfg` (zero when the vertex is inactive). -/
private lemma triRep_zero_v {K : Type u} [Field K] {cfg : TriCfg} :
    (0 : TriRep K cfg).v0 = 0 ∧ (0 : TriRep K cfg).v1 = 0 ∧ (0 : TriRep K cfg).v2 = 0 ∧
      (0 : TriRep K cfg).v3 = 0 ∧ (0 : TriRep K cfg).v4 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma triRep_z0 {K : Type u} [Field K] {cfg : TriCfg} : (0 : TriRep K cfg).v0 = 0 := rfl
private lemma triRep_z1 {K : Type u} [Field K] {cfg : TriCfg} : (0 : TriRep K cfg).v1 = 0 := rfl
private lemma triRep_z2 {K : Type u} [Field K] {cfg : TriCfg} : (0 : TriRep K cfg).v2 = 0 := rfl
private lemma triRep_z3 {K : Type u} [Field K] {cfg : TriCfg} : (0 : TriRep K cfg).v3 = 0 := rfl
private lemma triRep_z4 {K : Type u} [Field K] {cfg : TriCfg} : (0 : TriRep K cfg).v4 = 0 := rfl

private lemma triRep_a0 {K : Type u} [Field K] {cfg : TriCfg} (x y : TriRep K cfg) :
    (x + y).v0 = x.v0 + y.v0 := rfl
private lemma triRep_a1 {K : Type u} [Field K] {cfg : TriCfg} (x y : TriRep K cfg) :
    (x + y).v1 = x.v1 + y.v1 := rfl
private lemma triRep_a2 {K : Type u} [Field K] {cfg : TriCfg} (x y : TriRep K cfg) :
    (x + y).v2 = x.v2 + y.v2 := rfl
private lemma triRep_a3 {K : Type u} [Field K] {cfg : TriCfg} (x y : TriRep K cfg) :
    (x + y).v3 = x.v3 + y.v3 := rfl
private lemma triRep_a4 {K : Type u} [Field K] {cfg : TriCfg} (x y : TriRep K cfg) :
    (x + y).v4 = x.v4 + y.v4 := rfl

private lemma triRep_s0 {K : Type u} [Field K] {cfg : TriCfg} (x : TriAlg K) (m : TriRep K cfg) :
    (x • m).v0 = bmul cfg.s0 (x.e0 * m.v0) := rfl
private lemma triRep_s1 {K : Type u} [Field K] {cfg : TriCfg} (x : TriAlg K) (m : TriRep K cfg) :
    (x • m).v1 = bmul cfg.s1 (x.e1 * m.v1) + bmul cfg.sa (x.a * m.v0) := rfl
private lemma triRep_s2 {K : Type u} [Field K] {cfg : TriCfg} (x : TriAlg K) (m : TriRep K cfg) :
    (x • m).v2 = bmul cfg.s2 (x.e2 * m.v2) + bmul cfg.sb (x.b * m.v1) := rfl
private lemma triRep_s3 {K : Type u} [Field K] {cfg : TriCfg} (x : TriAlg K) (m : TriRep K cfg) :
    (x • m).v3 = bmul cfg.s3 (x.e3 * m.v3) + bmul cfg.sc (x.c * m.v2) +
      bmul (cfg.sb && cfg.sc) (x.cb * m.v1) := rfl
private lemma triRep_s4 {K : Type u} [Field K] {cfg : TriCfg} (x : TriAlg K) (m : TriRep K cfg) :
    (x • m).v4 = bmul cfg.s4 (x.e4 * m.v4) + bmul cfg.sd (x.d * m.v3) +
      bmul cfg.se (x.e * m.v0) := rfl

private def triVec (K : Type u) [Field K] (cfg : TriCfg) (i : Fin 5) : TriRep K cfg :=
  match i with
  | 0 => ⟨bmul cfg.s0 1, 0, 0, 0, 0, fun h => by simp [bmul, h],
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | 1 => ⟨0, bmul cfg.s1 1, 0, 0, 0, fun _ => rfl, fun h => by simp [bmul, h],
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | 2 => ⟨0, 0, bmul cfg.s2 1, 0, 0, fun _ => rfl, fun _ => rfl,
      fun h => by simp [bmul, h], fun _ => rfl, fun _ => rfl⟩
  | 3 => ⟨0, 0, 0, bmul cfg.s3 1, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun h => by simp [bmul, h], fun _ => rfl⟩
  | 4 => ⟨0, 0, 0, 0, bmul cfg.s4 1, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun h => by simp [bmul, h]⟩

private lemma triRep_smul_alg {K : Type u} [Field K] {cfg : TriCfg} (c : K) (m : TriRep K cfg) :
    algebraMap K (TriAlg K) c • m =
      ⟨c * m.v0, c * m.v1, c * m.v2, c * m.v3, c * m.v4,
        fun h => by rw [m.h0 h, mul_zero], fun h => by rw [m.h1 h, mul_zero],
        fun h => by rw [m.h2 h, mul_zero], fun h => by rw [m.h3 h, mul_zero],
        fun h => by rw [m.h4 h, mul_zero]⟩ := by
  have hb : ∀ (b : Bool) (v : K), (b = false → v = 0) → bmul b (c * v) = c * v := by
    intro b v hv; cases b <;> simp [bmul, hv]
  rw [tri_algebraMap]
  apply TriRep.ext
  · exact hb cfg.s0 m.v0 m.h0
  · change bmul cfg.s1 (c * m.v1) + bmul cfg.sa (0 * m.v0) = c * m.v1
    simp only [zero_mul, bmul_zero, add_zero, hb cfg.s1 m.v1 m.h1]
  · change bmul cfg.s2 (c * m.v2) + bmul cfg.sb (0 * m.v1) = c * m.v2
    simp only [zero_mul, bmul_zero, add_zero, hb cfg.s2 m.v2 m.h2]
  · change bmul cfg.s3 (c * m.v3) + bmul cfg.sc (0 * m.v2) +
      bmul (cfg.sb && cfg.sc) (0 * m.v1) = c * m.v3
    simp only [zero_mul, bmul_zero, add_zero, hb cfg.s3 m.v3 m.h3]
  · change bmul cfg.s4 (c * m.v4) + bmul cfg.sd (0 * m.v3) + bmul cfg.se (0 * m.v0) = c * m.v4
    simp only [zero_mul, bmul_zero, add_zero, hb cfg.s4 m.v4 m.h4]

private lemma triRep_decomp {K : Type u} [Field K] {cfg : TriCfg} (m : TriRep K cfg) :
    m = algebraMap K (TriAlg K) m.v0 • triVec K cfg 0 +
      algebraMap K (TriAlg K) m.v1 • triVec K cfg 1 +
      algebraMap K (TriAlg K) m.v2 • triVec K cfg 2 +
      algebraMap K (TriAlg K) m.v3 • triVec K cfg 3 +
      algebraMap K (TriAlg K) m.v4 • triVec K cfg 4 := by
  have hb : ∀ (b : Bool) (v : K), (b = false → v = 0) → v * bmul b 1 = v := by
    intro b v hv; cases b <;> simp [bmul, hv]
  simp only [triRep_smul_alg, triVec]
  exact TriRep.ext (by simp [triRep_a0, hb cfg.s0 m.v0 m.h0])
    (by simp [triRep_a1, hb cfg.s1 m.v1 m.h1])
    (by simp [triRep_a2, hb cfg.s2 m.v2 m.h2])
    (by simp [triRep_a3, hb cfg.s3 m.v3 m.h3])
    (by simp [triRep_a4, hb cfg.s4 m.v4 m.h4])

private lemma triRep_finite (K : Type u) [Field K] (cfg : TriCfg) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (TriAlg K))).obj
      (ModuleCat.of (TriAlg K) (TriRep K cfg))) :=
  finite_restrictScalars_of_fg (triVec K cfg) fun m =>
    ⟨fun i => match i with | 0 => m.v0 | 1 => m.v1 | 2 => m.v2 | 3 => m.v3 | 4 => m.v4, by
      rw [Fin.sum_univ_five]
      exact triRep_decomp m⟩

/-- Every endomorphism of a connected string module `TriRep K cfg` is a `K`-scalar. -/
private lemma triRep_scalar_end (K : Type u) [Field K] (cfg : TriCfg)
    (hconn : ∀ c0 c1 c2 c3 c4 : K,
      (cfg.sa = true → c1 = c0) → (cfg.sb = true → c2 = c1) →
      (cfg.sc = true → c3 = c2) → (cfg.sd = true → c4 = c3) →
      (cfg.se = true → c4 = c0) →
      ∃ c : K, (cfg.s0 = true → c0 = c) ∧ (cfg.s1 = true → c1 = c) ∧
        (cfg.s2 = true → c2 = c) ∧ (cfg.s3 = true → c3 = c) ∧ (cfg.s4 = true → c4 = c))
    (f : ModuleCat.of (TriAlg K) (TriRep K cfg) ⟶
      ModuleCat.of (TriAlg K) (TriRep K cfg)) :
    ∃ c : K, ∀ m : TriRep K cfg, f m = algebraMap K (TriAlg K) c • m := by
  let c0 := (f (triVec K cfg 0)).v0
  let c1 := (f (triVec K cfg 1)).v1
  let c2 := (f (triVec K cfg 2)).v2
  let c3 := (f (triVec K cfg 3)).v3
  let c4 := (f (triVec K cfg 4)).v4
  have heq0 : f (triVec K cfg 0) = algebraMap K (TriAlg K) c0 • triVec K cfg 0 := by
    have h := f.hom.map_smul (triIdem K 0) (triVec K cfg 0)
    have hid : triIdem K 0 • triVec K cfg 0 = triVec K cfg 0 := by
      apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
        triIdem, triVec, mul_zero, zero_mul, one_mul, bmul_zero, add_zero]; try rfl
      cases cfg.s0 <;> rfl
    rw [hid] at h; rw [h, triRep_smul_alg]
    have hv : bmul cfg.s0 (f (triVec K cfg 0)).v0 = c0 * bmul cfg.s0 1 := by
      change bmul cfg.s0 c0 = c0 * bmul cfg.s0 1
      cases cfg.s0 <;> simp [bmul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, triIdem,
      triVec, zero_mul, mul_zero, one_mul, bmul_zero, add_zero]; exact hv
  have heq1 : f (triVec K cfg 1) = algebraMap K (TriAlg K) c1 • triVec K cfg 1 := by
    have h := f.hom.map_smul (triIdem K 1) (triVec K cfg 1)
    have hid : triIdem K 1 • triVec K cfg 1 = triVec K cfg 1 := by
      apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
        triIdem, triVec, mul_zero, zero_mul, one_mul, bmul_zero, add_zero]; try rfl
      cases cfg.s1 <;> rfl
    rw [hid] at h; rw [h, triRep_smul_alg]
    have hv : bmul cfg.s1 (f (triVec K cfg 1)).v1 = c1 * bmul cfg.s1 1 := by
      change bmul cfg.s1 c1 = c1 * bmul cfg.s1 1
      cases cfg.s1 <;> simp [bmul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, triIdem,
      triVec, zero_mul, mul_zero, one_mul, bmul_zero, add_zero]; exact hv
  have heq2 : f (triVec K cfg 2) = algebraMap K (TriAlg K) c2 • triVec K cfg 2 := by
    have h := f.hom.map_smul (triIdem K 2) (triVec K cfg 2)
    have hid : triIdem K 2 • triVec K cfg 2 = triVec K cfg 2 := by
      apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
        triIdem, triVec, mul_zero, zero_mul, one_mul, bmul_zero, add_zero]; try rfl
      cases cfg.s2 <;> rfl
    rw [hid] at h; rw [h, triRep_smul_alg]
    have hv : bmul cfg.s2 (f (triVec K cfg 2)).v2 = c2 * bmul cfg.s2 1 := by
      change bmul cfg.s2 c2 = c2 * bmul cfg.s2 1
      cases cfg.s2 <;> simp [bmul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, triIdem,
      triVec, zero_mul, mul_zero, one_mul, bmul_zero, add_zero]; exact hv
  have heq3 : f (triVec K cfg 3) = algebraMap K (TriAlg K) c3 • triVec K cfg 3 := by
    have h := f.hom.map_smul (triIdem K 3) (triVec K cfg 3)
    have hid : triIdem K 3 • triVec K cfg 3 = triVec K cfg 3 := by
      apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
        triIdem, triVec, mul_zero, zero_mul, one_mul, bmul_zero, add_zero]; try rfl
      cases cfg.s3 <;> rfl
    rw [hid] at h; rw [h, triRep_smul_alg]
    have hv : bmul cfg.s3 (f (triVec K cfg 3)).v3 = c3 * bmul cfg.s3 1 := by
      change bmul cfg.s3 c3 = c3 * bmul cfg.s3 1
      cases cfg.s3 <;> simp [bmul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, triIdem,
      triVec, zero_mul, mul_zero, one_mul, bmul_zero, add_zero]; exact hv
  have heq4 : f (triVec K cfg 4) = algebraMap K (TriAlg K) c4 • triVec K cfg 4 := by
    have h := f.hom.map_smul (triIdem K 4) (triVec K cfg 4)
    have hid : triIdem K 4 • triVec K cfg 4 = triVec K cfg 4 := by
      apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
        triIdem, triVec, mul_zero, one_mul, bmul_zero, add_zero]; try rfl
      cases cfg.s4 <;> rfl
    rw [hid] at h; rw [h, triRep_smul_alg]
    have hv : bmul cfg.s4 (f (triVec K cfg 4)).v4 = c4 * bmul cfg.s4 1 := by
      change bmul cfg.s4 c4 = c4 * bmul cfg.s4 1
      cases cfg.s4 <;> simp [bmul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, triIdem,
      triVec, zero_mul, mul_zero, one_mul, bmul_zero, add_zero]; exact hv
  obtain ⟨c, hc0, hc1, hc2, hc3, hc4⟩ := hconn c0 c1 c2 c3 c4
    (fun hsa => by
      obtain ⟨h0, h1⟩ := cfg.ha hsa
      have h := congrArg (fun z => z.v1) (f.hom.map_smul (triA K) (triVec K cfg 0))
      have ha0 : triA K • triVec K cfg 0 = triVec K cfg 1 := by
        apply TriRep.ext <;> simp [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
          triRep_s4, triA, triVec, bmul, hsa, h0, h1]
      rw [ha0] at h
      change c1 = bmul cfg.s1 (0 * _) + bmul cfg.sa (1 * c0) at h
      simpa [bmul, hsa] using h)
    (fun hsb => by
      obtain ⟨h1, h2⟩ := cfg.hb hsb
      have h := congrArg (fun z => z.v2) (f.hom.map_smul (triB K) (triVec K cfg 1))
      have hb1 : triB K • triVec K cfg 1 = triVec K cfg 2 := by
        apply TriRep.ext <;> simp [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
          triRep_s4, triB, triVec, bmul, hsb, h1, h2]
      rw [hb1] at h
      change c2 = bmul cfg.s2 (0 * _) + bmul cfg.sb (1 * c1) at h
      simpa [bmul, hsb] using h)
    (fun hsc => by
      obtain ⟨h2, h3⟩ := cfg.hc hsc
      have h := congrArg (fun z => z.v3) (f.hom.map_smul (triC K) (triVec K cfg 2))
      have hc2' : triC K • triVec K cfg 2 = triVec K cfg 3 := by
        apply TriRep.ext <;> simp [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
          triRep_s4, triC, triVec, bmul, hsc, h2, h3]
      rw [hc2'] at h
      change c3 = bmul cfg.s3 (0 * _) + bmul cfg.sc (1 * c2) + bmul _ (0 * _) at h
      simpa [bmul, hsc] using h)
    (fun hsd => by
      obtain ⟨h3, h4⟩ := cfg.hd hsd
      have h := congrArg (fun z => z.v4) (f.hom.map_smul (triD K) (triVec K cfg 3))
      have hd3 : triD K • triVec K cfg 3 = triVec K cfg 4 := by
        apply TriRep.ext <;> simp [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
          triRep_s4, triD, triVec, bmul, hsd, h3, h4]
      rw [hd3] at h
      change c4 = bmul cfg.s4 (0 * _) + bmul cfg.sd (1 * c3) + bmul cfg.se (0 * _) at h
      simpa [bmul, hsd] using h)
    (fun hse => by
      obtain ⟨h0, h4⟩ := cfg.he hse
      have h := congrArg (fun z => z.v4) (f.hom.map_smul (triE K) (triVec K cfg 0))
      have he0 : triE K • triVec K cfg 0 = triVec K cfg 4 := by
        apply TriRep.ext <;> simp [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
          triRep_s4, triE, triVec, bmul, hse, h0, h4]
      rw [he0] at h
      change c4 = bmul cfg.s4 (0 * _) + bmul cfg.sd (0 * _) + bmul cfg.se (1 * c0) at h
      simpa [bmul, hse] using h)
  have hrep : ∀ (i : Fin 5) (ci : K),
      f (triVec K cfg i) = algebraMap K (TriAlg K) ci • triVec K cfg i →
      ((match i with | 0 => cfg.s0 | 1 => cfg.s1 | 2 => cfg.s2 | 3 => cfg.s3 | 4 => cfg.s4) =
        true → ci = c) →
      f (triVec K cfg i) = algebraMap K (TriAlg K) c • triVec K cfg i := by
    intro i ci hfi hci
    fin_cases i
    · dsimp only at hci; cases hs : cfg.s0
      · have hz : triVec K cfg 0 = 0 := by apply TriRep.ext <;> simp [triRep_z0, triRep_z1,
        triRep_z2, triRep_z3, triRep_z4, triVec, bmul, hs]
        change f (triVec K cfg 0) = algebraMap K (TriAlg K) c • triVec K cfg 0
        rw [hz, map_zero, smul_zero]
      · rw [hfi, hci hs]
    · dsimp only at hci; cases hs : cfg.s1
      · have hz : triVec K cfg 1 = 0 := by apply TriRep.ext <;> simp [triRep_z0, triRep_z1,
        triRep_z2, triRep_z3, triRep_z4, triVec, bmul, hs]
        change f (triVec K cfg 1) = algebraMap K (TriAlg K) c • triVec K cfg 1
        rw [hz, map_zero, smul_zero]
      · rw [hfi, hci hs]
    · dsimp only at hci; cases hs : cfg.s2
      · have hz : triVec K cfg 2 = 0 := by apply TriRep.ext <;> simp [triRep_z0, triRep_z1,
        triRep_z2, triRep_z3, triRep_z4, triVec, bmul, hs]
        change f (triVec K cfg 2) = algebraMap K (TriAlg K) c • triVec K cfg 2
        rw [hz, map_zero, smul_zero]
      · rw [hfi, hci hs]
    · dsimp only at hci; cases hs : cfg.s3
      · have hz : triVec K cfg 3 = 0 := by apply TriRep.ext <;> simp [triRep_z0, triRep_z1,
        triRep_z2, triRep_z3, triRep_z4, triVec, bmul, hs]
        change f (triVec K cfg 3) = algebraMap K (TriAlg K) c • triVec K cfg 3
        rw [hz, map_zero, smul_zero]
      · rw [hfi, hci hs]
    · dsimp only at hci; cases hs : cfg.s4
      · have hz : triVec K cfg 4 = 0 := by apply TriRep.ext <;> simp [triRep_z0, triRep_z1,
        triRep_z2, triRep_z3, triRep_z4, triVec, bmul, hs]
        change f (triVec K cfg 4) = algebraMap K (TriAlg K) c • triVec K cfg 4
        rw [hz, map_zero, smul_zero]
      · rw [hfi, hci hs]
  refine ⟨c, fun m => ?_⟩
  have hsc : ∀ (r : K) (v : TriRep K cfg),
      algebraMap K (TriAlg K) r • (algebraMap K (TriAlg K) c • v) =
        algebraMap K (TriAlg K) c • (algebraMap K (TriAlg K) r • v) := fun r v => by
    rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul]
  conv_lhs => rw [triRep_decomp m]
  conv_rhs => rw [triRep_decomp m]
  simp only [map_add, map_smul, smul_add,
    hrep 0 c0 heq0 hc0, hrep 1 c1 heq1 hc1, hrep 2 c2 heq2 hc2,
    hrep 3 c3 heq3 hc3, hrep 4 c4 heq4 hc4, hsc]

/-- The `14` string-module configurations of `TriAlg K`. -/
private def mkCfg (s0 s1 s2 s3 s4 sa sb sc sd se : Bool)
    (ha : sa = true → s0 = true ∧ s1 = true := by intro h; cases h)
    (hb : sb = true → s1 = true ∧ s2 = true := by intro h; cases h)
    (hc : sc = true → s2 = true ∧ s3 = true := by intro h; cases h)
    (hd : sd = true → s3 = true ∧ s4 = true := by intro h; cases h)
    (he : se = true → s0 = true ∧ s4 = true := by intro h; cases h)
    (hba : sa = false ∨ sb = false := by left; rfl)
    (hdc : sc = false ∨ sd = false := by left; rfl) : TriCfg :=
  ⟨s0, s1, s2, s3, s4, sa, sb, sc, sd, se, ha, hb, hc, hd, he, hba, hdc⟩

private def cfgS0 : TriCfg := mkCfg true false false false false false false false false false
private def cfgS1 : TriCfg := mkCfg false true false false false false false false false false
private def cfgS2 : TriCfg := mkCfg false false true false false false false false false false
private def cfgS3 : TriCfg := mkCfg false false false true false false false false false false
private def cfgS4 : TriCfg := mkCfg false false false false true false false false false false
private def cfgM01 : TriCfg := mkCfg true true false false false true false false false false
  (ha := fun _ => ⟨rfl, rfl⟩) (hba := by right; rfl)
private def cfgM12 : TriCfg := mkCfg false true true false false false true false false false
  (hb := fun _ => ⟨rfl, rfl⟩)
private def cfgP2 : TriCfg := mkCfg false false true true false false false true false false
  (hc := fun _ => ⟨rfl, rfl⟩) (hdc := by right; rfl)
private def cfgP3 : TriCfg := mkCfg false false false true true false false false true false
  (hd := fun _ => ⟨rfl, rfl⟩)
private def cfgM04 : TriCfg := mkCfg true false false false true false false false false true
  (he := fun _ => ⟨rfl, rfl⟩)
private def cfgP0 : TriCfg := mkCfg true true false false true true false false false true
  (ha := fun _ => ⟨rfl, rfl⟩) (he := fun _ => ⟨rfl, rfl⟩) (hba := by right; rfl)
private def cfgP1 : TriCfg := mkCfg false true true true false false true true false false
  (hb := fun _ => ⟨rfl, rfl⟩) (hc := fun _ => ⟨rfl, rfl⟩) (hdc := by right; rfl)
private def cfgM043 : TriCfg := mkCfg true false false true true false false false true true
  (hd := fun _ => ⟨rfl, rfl⟩) (he := fun _ => ⟨rfl, rfl⟩)
private def cfgM1043 : TriCfg := mkCfg true true false true true true false false true true
  (ha := fun _ => ⟨rfl, rfl⟩) (hd := fun _ => ⟨rfl, rfl⟩) (he := fun _ => ⟨rfl, rfl⟩)
  (hba := by right; rfl)

private def triCfg (k : Fin 14) : TriCfg :=
  match k with
  | 0 => cfgS0 | 1 => cfgS1 | 2 => cfgS2 | 3 => cfgS3 | 4 => cfgS4
  | 5 => cfgM01 | 6 => cfgM12 | 7 => cfgP2 | 8 => cfgP3 | 9 => cfgM04
  | 10 => cfgP0 | 11 => cfgP1 | 12 => cfgM043 | 13 => cfgM1043

private def triInd (K : Type u) [Field K] (k : Fin 14) : ModuleCat.{u} (TriAlg K) :=
  ModuleCat.of (TriAlg K) (TriRep K (triCfg k))

private instance triRepNontrivial (K : Type u) [Field K] (k : Fin 14) :
    Nontrivial (TriRep K (triCfg k)) := by
  fin_cases k
  · exact ⟨0, triVec K cfgS0 0, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)⟩
  · exact ⟨0, triVec K cfgS1 1, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v1) h)⟩
  · exact ⟨0, triVec K cfgS2 2, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v2) h)⟩
  · exact ⟨0, triVec K cfgS3 3, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v3) h)⟩
  · exact ⟨0, triVec K cfgS4 4, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v4) h)⟩
  · exact ⟨0, triVec K cfgM01 0, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)⟩
  · exact ⟨0, triVec K cfgM12 1, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v1) h)⟩
  · exact ⟨0, triVec K cfgP2 2, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v2) h)⟩
  · exact ⟨0, triVec K cfgP3 3, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v3) h)⟩
  · exact ⟨0, triVec K cfgM04 0, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)⟩
  · exact ⟨0, triVec K cfgP0 0, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)⟩
  · exact ⟨0, triVec K cfgP1 1, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v1) h)⟩
  · exact ⟨0, triVec K cfgM043 0, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)⟩
  · exact ⟨0, triVec K cfgM1043 0, fun h => zero_ne_one (α := K) (by
      simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
        cfgS0, cfgS1, cfgS2, cfgS3, cfgS4, cfgM01, cfgM12, cfgP2, cfgP3, cfgM04,
        cfgP0, cfgP1, cfgM043, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)⟩

private lemma triInd_scalar_end (K : Type u) [Field K] (k : Fin 14) :
    ∀ f : triInd K k ⟶ triInd K k,
      ∃ c : K, ∀ m : triInd K k, f m = algebraMap K (TriAlg K) c • m := by
  refine triRep_scalar_end K (triCfg k) fun c0 c1 c2 c3 c4 ha hb hc hd he => ?_
  fin_cases k
  · exact ⟨c0, by simp [triCfg, cfgS0, mkCfg]⟩
  · exact ⟨c1, by simp [triCfg, cfgS1, mkCfg]⟩
  · exact ⟨c2, by simp [triCfg, cfgS2, mkCfg]⟩
  · exact ⟨c3, by simp [triCfg, cfgS3, mkCfg]⟩
  · exact ⟨c4, by simp [triCfg, cfgS4, mkCfg]⟩
  · exact ⟨c0, by simp [triCfg, cfgM01, mkCfg, ha rfl]⟩
  · exact ⟨c1, by simp [triCfg, cfgM12, mkCfg, hb rfl]⟩
  · exact ⟨c2, by simp [triCfg, cfgP2, mkCfg, hc rfl]⟩
  · exact ⟨c3, by simp [triCfg, cfgP3, mkCfg, hd rfl]⟩
  · exact ⟨c0, by simp [triCfg, cfgM04, mkCfg, he rfl]⟩
  · exact ⟨c0, by simp [triCfg, cfgP0, mkCfg, ha rfl, he rfl]⟩
  · exact ⟨c1, by simp [triCfg, cfgP1, mkCfg, hb rfl, hc rfl]⟩
  · exact ⟨c4, by simp [triCfg, cfgM043, mkCfg, (hd rfl).symm, (he rfl).symm]⟩
  · exact ⟨c0, by
      have h4 : c4 = c0 := he rfl
      have h3 : c3 = c0 := (hd rfl).symm.trans h4
      simp [triCfg, cfgM1043, mkCfg, ha rfl, h3, h4]⟩

/-- All `14` string modules have pairwise distinct vertex-support vectors, hence are pairwise
non-isomorphic. -/
private lemma triRep_supp_iff (K : Type u) [Field K] (cfg : TriCfg) (i : Fin 5) :
    (∃ m : TriRep K cfg, triIdem K i • m ≠ 0) ↔
      (match i with
        | 0 => cfg.s0 | 1 => cfg.s1 | 2 => cfg.s2 | 3 => cfg.s3 | 4 => cfg.s4) = true := by
  fin_cases i
  · cases hs : cfg.s0
    · simp only [Fin.zero_eta, Fin.isValue, Bool.false_eq_true, iff_false, not_exists, not_not]
      intro m; apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
        triRep_s4, triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs,
        bmul, add_zero, ite_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Fin.zero_eta, Fin.isValue, iff_true]
      exact ⟨triVec K cfg 0, fun h => one_ne_zero (α := K) (by
        have hv := congrArg (fun z => z.v0) h
        rw [triRep_s0, triRep_z0] at hv
        simp [triIdem, triVec, bmul, hs] at hv)⟩
  · cases hs : cfg.s1
    · simp only [Fin.mk_one, Fin.isValue, Bool.false_eq_true, iff_false, not_exists, not_not]
      intro m; apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
        triRep_s4, triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs,
        bmul, add_zero, ite_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Fin.mk_one, Fin.isValue, iff_true]
      exact ⟨triVec K cfg 1, fun h => one_ne_zero (α := K) (by
        have hv := congrArg (fun z => z.v1) h
        rw [triRep_s1, triRep_z1] at hv
        simp [triIdem, triVec, bmul, hs] at hv)⟩
  · cases hs : cfg.s2
    · simp only [Fin.reduceFinMk, Fin.isValue, Bool.false_eq_true, iff_false, not_exists,
        not_not]
      intro m; apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
        triRep_s4, triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs,
        bmul, add_zero, ite_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
      exact ⟨triVec K cfg 2, fun h => one_ne_zero (α := K) (by
        have hv := congrArg (fun z => z.v2) h
        rw [triRep_s2, triRep_z2] at hv
        simp [triIdem, triVec, bmul, hs] at hv)⟩
  · cases hs : cfg.s3
    · simp only [Fin.reduceFinMk, Fin.isValue, Bool.false_eq_true, iff_false, not_exists,
        not_not]
      intro m; apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
        triRep_s4, triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs,
        bmul, add_zero, ite_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
      exact ⟨triVec K cfg 3, fun h => one_ne_zero (α := K) (by
        have hv := congrArg (fun z => z.v3) h
        rw [triRep_s3, triRep_z3] at hv
        simp [triIdem, triVec, bmul, hs] at hv)⟩
  · cases hs : cfg.s4
    · simp only [Fin.reduceFinMk, Fin.isValue, Bool.false_eq_true, iff_false, not_exists,
        not_not]
      intro m; apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3,
        triRep_s4, triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs,
        bmul, add_zero, ite_self, Bool.false_eq_true, ↓reduceIte]
    · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
      exact ⟨triVec K cfg 4, fun h => one_ne_zero (α := K) (by
        have hv := congrArg (fun z => z.v4) h
        rw [triRep_s4, triRep_z4] at hv
        simp [triIdem, triVec, bmul, hs] at hv)⟩

private lemma triInd_pairwise_noniso (K : Type u) [Field K] (k l : Fin 14)
    (hiso : Nonempty (triInd K k ≅ triInd K l)) : k = l := by
  obtain ⟨e⟩ := hiso
  have hs : ∀ i : Fin 5,
      ((match i with
        | 0 => (triCfg k).s0 | 1 => (triCfg k).s1 | 2 => (triCfg k).s2
        | 3 => (triCfg k).s3 | 4 => (triCfg k).s4) = true) ↔
      ((match i with
        | 0 => (triCfg l).s0 | 1 => (triCfg l).s1 | 2 => (triCfg l).s2
        | 3 => (triCfg l).s3 | 4 => (triCfg l).s4) = true) := fun i =>
    (triRep_supp_iff K (triCfg k) i).symm.trans
      ((smul_ne_zero_iff_of_iso e (triIdem K i)).trans (triRep_supp_iff K (triCfg l) i))
  have hsig : ((triCfg k).s0, (triCfg k).s1, (triCfg k).s2, (triCfg k).s3, (triCfg k).s4) =
      ((triCfg l).s0, (triCfg l).s1, (triCfg l).s2, (triCfg l).s3, (triCfg l).s4) := by
    have beq : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by
      intro a b h; cases a <;> cases b <;> simp_all
    exact Prod.ext (beq _ _ (hs 0)) (Prod.ext (beq _ _ (hs 1))
      (Prod.ext (beq _ _ (hs 2)) (Prod.ext (beq _ _ (hs 3)) (beq _ _ (hs 4)))))
  let dec : Bool × Bool × Bool × Bool × Bool → Fin 14 := fun b => match b with
    | (true, false, false, false, false) => 0
    | (false, true, false, false, false) => 1
    | (false, false, true, false, false) => 2
    | (false, false, false, true, false) => 3
    | (false, false, false, false, true) => 4
    | (true, true, false, false, false) => 5
    | (false, true, true, false, false) => 6
    | (false, false, true, true, false) => 7
    | (false, false, false, true, true) => 8
    | (true, false, false, false, true) => 9
    | (true, true, false, false, true) => 10
    | (false, true, true, true, false) => 11
    | (true, false, false, true, true) => 12
    | _ => 13
  have hdec : ∀ j : Fin 14,
      dec ((triCfg j).s0, (triCfg j).s1, (triCfg j).s2, (triCfg j).s3, (triCfg j).s4) = j := by
    intro j; fin_cases j <;> rfl
  rw [← hdec k, hsig, hdec l]

/-- Projectivity of the five indecomposable projective modules `P(0)..P(4)` of `TriAlg K`. -/
private lemma triP0_proj (K : Type u) [Field K] :
    Projective (ModuleCat.of (TriAlg K) (TriRep K cfgP0)) :=
  projective_of_retract_self
    { toFun := fun m => ⟨m.v0, 0, 0, 0, 0, m.v1, 0, 0, 0, m.v4, 0⟩
      map_add' := fun _ _ => by simp only [tri_add_eq, triRep_a0, triRep_a1, triRep_a4, add_zero]
      map_smul' := fun _ _ => by (change _ = _ * _; apply TriAlg.ext) <;>
        (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s4, tri_mul_eq]; simp [bmul,
        cfgP0, mkCfg, bmul]) }
    { toFun := fun x => ⟨x.e0, x.a, 0, 0, x.e,
        by simp [cfgP0, mkCfg], by simp [cfgP0, mkCfg], fun _ => rfl, fun _ => rfl,
        by simp [cfgP0, mkCfg]⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero, tri_add_eq]
      map_smul' := fun _ _ => by apply TriRep.ext <;> (simp only [RingHom.id_apply, tri_smul_self,
        triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, tri_mul_eq]; simp [bmul, cfgP0,
        mkCfg, bmul]) }
    (fun m => by apply TriRep.ext <;> simp [m.h2 rfl, m.h3 rfl])

private lemma triP1_proj (K : Type u) [Field K] :
    Projective (ModuleCat.of (TriAlg K) (TriRep K cfgP1)) :=
  projective_of_retract_self
    { toFun := fun m => ⟨0, m.v1, 0, 0, 0, 0, m.v2, 0, 0, 0, m.v3⟩
      map_add' := fun _ _ => by simp only [tri_add_eq, triRep_a1, triRep_a2, triRep_a3, add_zero]
      map_smul' := fun _ _ => by (change _ = _ * _; apply TriAlg.ext) <;>
        (simp only [RingHom.id_apply, triRep_s1, triRep_s2, triRep_s3, tri_mul_eq]; simp [bmul,
        cfgP1, mkCfg, bmul]) }
    { toFun := fun x => ⟨0, x.e1, x.b, x.cb, 0, fun _ => rfl,
        by simp [cfgP1, mkCfg], by simp [cfgP1, mkCfg], by simp [cfgP1, mkCfg], fun _ => rfl⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero, tri_add_eq]
      map_smul' := fun _ _ => by apply TriRep.ext <;> (simp only [RingHom.id_apply, tri_smul_self,
        triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, tri_mul_eq]; simp [bmul, cfgP1,
        mkCfg, bmul]) }
    (fun m => by apply TriRep.ext <;> simp [m.h0 rfl, m.h4 rfl])

private lemma triP2_proj (K : Type u) [Field K] :
    Projective (ModuleCat.of (TriAlg K) (TriRep K cfgP2)) :=
  projective_of_retract_self
    { toFun := fun m => ⟨0, 0, m.v2, 0, 0, 0, 0, m.v3, 0, 0, 0⟩
      map_add' := fun _ _ => by simp only [tri_add_eq, triRep_a2, triRep_a3, add_zero]
      map_smul' := fun _ _ => by (change _ = _ * _; apply TriAlg.ext) <;>
        (simp only [RingHom.id_apply, triRep_s2, triRep_s3, tri_mul_eq]; simp [bmul, cfgP2, mkCfg,
        bmul]) }
    { toFun := fun x => ⟨0, 0, x.e2, x.c, 0, fun _ => rfl, fun _ => rfl,
        by simp [cfgP2, mkCfg], by simp [cfgP2, mkCfg], fun _ => rfl⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero, tri_add_eq]
      map_smul' := fun _ _ => by apply TriRep.ext <;> (simp only [RingHom.id_apply, tri_smul_self,
        triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, tri_mul_eq]; simp [bmul, cfgP2,
        mkCfg, bmul]) }
    (fun m => by apply TriRep.ext <;> simp [m.h0 rfl, m.h1 rfl, m.h4 rfl])

private lemma triP3_proj (K : Type u) [Field K] :
    Projective (ModuleCat.of (TriAlg K) (TriRep K cfgP3)) :=
  projective_of_retract_self
    { toFun := fun m => ⟨0, 0, 0, m.v3, 0, 0, 0, 0, m.v4, 0, 0⟩
      map_add' := fun _ _ => by simp only [tri_add_eq, triRep_a3, triRep_a4, add_zero]
      map_smul' := fun _ _ => by (change _ = _ * _; apply TriAlg.ext) <;>
        (simp only [RingHom.id_apply, triRep_s3, triRep_s4, tri_mul_eq]; simp [bmul, cfgP3, mkCfg,
        bmul]) }
    { toFun := fun x => ⟨0, 0, 0, x.e3, x.d, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        by simp [cfgP3, mkCfg], by simp [cfgP3, mkCfg]⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero, tri_add_eq]
      map_smul' := fun _ _ => by apply TriRep.ext <;> (simp only [RingHom.id_apply, tri_smul_self,
        triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, tri_mul_eq]; simp [bmul, cfgP3,
        mkCfg, bmul]) }
    (fun m => by apply TriRep.ext <;> simp [m.h0 rfl, m.h1 rfl, m.h2 rfl])

private lemma triP4_proj (K : Type u) [Field K] :
    Projective (ModuleCat.of (TriAlg K) (TriRep K cfgS4)) :=
  projective_of_retract_self
    { toFun := fun m => ⟨0, 0, 0, 0, m.v4, 0, 0, 0, 0, 0, 0⟩
      map_add' := fun _ _ => by simp only [tri_add_eq, triRep_a4, add_zero]
      map_smul' := fun _ _ => by (change _ = _ * _; apply TriAlg.ext) <;>
        (simp only [RingHom.id_apply, triRep_s4, tri_mul_eq]; simp [bmul, cfgS4, mkCfg, bmul]) }
    { toFun := fun x => ⟨0, 0, 0, 0, x.e4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, by simp [cfgS4, mkCfg]⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero, tri_add_eq]
      map_smul' := fun _ _ => by apply TriRep.ext <;> (simp only [RingHom.id_apply, tri_smul_self,
        triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4, tri_mul_eq]; simp [bmul, cfgS4,
        mkCfg, bmul]) }
    (fun m => by apply TriRep.ext <;> simp [m.h0 rfl, m.h1 rfl, m.h2 rfl, m.h3 rfl])

/-- Hom-vanishing lemmas from cyclic top modules `S4, P2, S3, S1` into modules missing their top. -/
private lemma triS4_hom_zero {K : Type u} [Field K] {cfg : TriCfg} (hs : cfg.s4 = false)
    (φ : TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfg) (x : TriRep K cfgS4) : φ x = 0 := by
  have h1 : φ (triVec K cfgS4 4) = 0 := by
    have he : triIdem K 4 • triVec K cfgS4 4 = triVec K cfgS4 4 := by
      apply TriRep.ext <;> (
        simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
        simp [triIdem, triVec, cfgS4, mkCfg, bmul])
    rw [← he, map_smul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
      triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs, bmul, add_zero,
      ite_self, Bool.false_eq_true, ↓reduceIte]
  have hx : x = algebraMap K (TriAlg K) x.v4 • triVec K cfgS4 4 := by
    rw [triRep_smul_alg]
    apply TriRep.ext <;> simp [triVec, cfgS4, mkCfg, bmul, x.h0 rfl, x.h1 rfl, x.h2 rfl, x.h3 rfl]
  rw [hx, map_smul, h1, smul_zero]

private lemma triP2_hom_zero {K : Type u} [Field K] {cfg : TriCfg} (hs : cfg.s2 = false)
    (φ : TriRep K cfgP2 →ₗ[TriAlg K] TriRep K cfg) (x : TriRep K cfgP2) : φ x = 0 := by
  have h1 : φ (triVec K cfgP2 2) = 0 := by
    have he : triIdem K 2 • triVec K cfgP2 2 = triVec K cfgP2 2 := by
      apply TriRep.ext <;> (
        simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
        simp [triIdem, triVec, cfgP2, mkCfg, bmul])
    rw [← he, map_smul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
      triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs, bmul, add_zero,
      ite_self, Bool.false_eq_true, ↓reduceIte]
  have hx : x = (⟨0, 0, x.v2, 0, 0, 0, 0, x.v3, 0, 0, 0⟩ : TriAlg K) • triVec K cfgP2 2 := by
    apply TriRep.ext <;>
      (simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]; simp [triVec, cfgP2,
        mkCfg, bmul, x.h0 rfl, x.h1 rfl, x.h4 rfl])
  rw [hx, map_smul, h1, smul_zero]

private lemma triS3_hom_zero {K : Type u} [Field K] {cfg : TriCfg} (hs : cfg.s3 = false)
    (φ : TriRep K cfgS3 →ₗ[TriAlg K] TriRep K cfg) (x : TriRep K cfgS3) : φ x = 0 := by
  have h1 : φ (triVec K cfgS3 3) = 0 := by
    have he : triIdem K 3 • triVec K cfgS3 3 = triVec K cfgS3 3 := by
      apply TriRep.ext <;> (
        simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
        simp [triIdem, triVec, cfgS3, mkCfg, bmul])
    rw [← he, map_smul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
      triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs, bmul, add_zero,
      ite_self, Bool.false_eq_true, ↓reduceIte]
  have hx : x = algebraMap K (TriAlg K) x.v3 • triVec K cfgS3 3 := by
    rw [triRep_smul_alg]
    apply TriRep.ext <;> simp [triVec, cfgS3, mkCfg, bmul, x.h0 rfl, x.h1 rfl, x.h2 rfl, x.h4 rfl]
  rw [hx, map_smul, h1, smul_zero]

private lemma triS1_hom_zero {K : Type u} [Field K] {cfg : TriCfg} (hs : cfg.s1 = false)
    (φ : TriRep K cfgS1 →ₗ[TriAlg K] TriRep K cfg) (x : TriRep K cfgS1) : φ x = 0 := by
  have h1 : φ (triVec K cfgS1 1) = 0 := by
    have he : triIdem K 1 • triVec K cfgS1 1 = triVec K cfgS1 1 := by
      apply TriRep.ext <;> (
        simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
        simp [triIdem, triVec, cfgS1, mkCfg, bmul])
    rw [← he, map_smul]
    apply TriRep.ext <;> simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4,
      triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triIdem, zero_mul, hs, bmul, add_zero,
      ite_self, Bool.false_eq_true, ↓reduceIte]
  have hx : x = algebraMap K (TriAlg K) x.v1 • triVec K cfgS1 1 := by
    rw [triRep_smul_alg]
    apply TriRep.ext <;> simp [triVec, cfgS1, mkCfg, bmul, x.h0 rfl, x.h2 rfl, x.h3 rfl, x.h4 rfl]
  rw [hx, map_smul, h1, smul_zero]

/-- Reusable constructor for `TriAlg K`-linear maps between `TriRep`s and their binary products,
plus clean `Ext` vanishing for all `14` indecomposables of `TriAlg K`. -/
private lemma triS3_ext {K : Type u} [Field K] :
    (∀ {cfg : TriCfg}, cfg.s4 = false → ∀ i : ℕ, 0 < i →
      Subsingleton (Abelian.Ext (ModuleCat.of (TriAlg K) (TriRep K cfgS3))
        (ModuleCat.of (TriAlg K) (TriRep K cfg)) i)) ∧
    (∀ (Y : ModuleCat.{u} (TriAlg K)) (k : ℕ),
      Subsingleton (Abelian.Ext (ModuleCat.of (TriAlg K) (TriRep K cfgS3)) Y (k + 2))) := by
  let f : TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfgP3 :=
    { toFun := fun x => ⟨0, 0, 0, 0, x.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, (fun h => by cases h)⟩
      map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
        (add_zero 0).symm rfl
      map_smul' := fun _ _ => by
        apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
          triRep_s3, triRep_s4]; simp [bmul, cfgS4, cfgP3, mkCfg]) }
  let g : TriRep K cfgP3 →ₗ[TriAlg K] TriRep K cfgS3 :=
    { toFun := fun x => ⟨0, 0, 0, x.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        (fun h => by cases h), fun _ => rfl⟩
      map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
        rfl (add_zero 0).symm
      map_smul' := fun _ _ => by
        apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
          triRep_s3, triRep_s4]; simp [bmul, cfgP3, cfgS3, mkCfg]) }
  have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
  have hinj : Function.Injective f := fun x y h => TriRep.ext
    ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
    ((x.h2 rfl).trans (y.h2 rfl).symm) ((x.h3 rfl).trans (y.h3 rfl).symm)
      (congrArg (fun z => z.v4) h)
  have hsurj : Function.Surjective g := fun y =>
    ⟨⟨0, 0, 0, y.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      (fun h => by cases h), fun _ => rfl⟩,
      TriRep.ext (y.h0 rfl).symm (y.h1 rfl).symm (y.h2 rfl).symm rfl (y.h4 rfl).symm⟩
  have hex : ∀ p : TriRep K cfgP3, g p = 0 → ∃ x, f x = p := fun p hp =>
    ⟨⟨0, 0, 0, 0, p.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      (fun h => by cases h)⟩,
      TriRep.ext (p.h0 rfl).symm (p.h1 rfl).symm (p.h2 rfl).symm
        (congrArg (fun z => z.v3) hp).symm rfl⟩
  exact ⟨fun hs => ext_vanish_pdim_one (triP4_proj K) (triP3_proj K) f g hc hinj hsurj hex
      (fun φ => ⟨0, fun x => (triS4_hom_zero hs φ x).symm⟩),
    fun Y k => subsingleton_ext_succ_of_ses Y (triP3_proj K) f g hc hinj hsurj hex k
      (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP4_proj K) k)⟩

private lemma triS1_ext {K : Type u} [Field K] :
    (∀ {cfg : TriCfg}, cfg.s2 = false → ∀ i : ℕ, 0 < i →
      Subsingleton (Abelian.Ext (ModuleCat.of (TriAlg K) (TriRep K cfgS1))
        (ModuleCat.of (TriAlg K) (TriRep K cfg)) i)) ∧
    (∀ (Y : ModuleCat.{u} (TriAlg K)) (k : ℕ),
      Subsingleton (Abelian.Ext (ModuleCat.of (TriAlg K) (TriRep K cfgS1)) Y (k + 2))) := by
  let f : TriRep K cfgP2 →ₗ[TriAlg K] TriRep K cfgP1 :=
    { toFun := fun x => ⟨0, 0, x.v2, x.v3, 0, fun _ => rfl, fun _ => rfl,
        (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩
      map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm rfl rfl
        (add_zero 0).symm
      map_smul' := fun _ _ => by
        apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
          triRep_s3, triRep_s4]; simp [bmul, cfgP2, cfgP1, mkCfg]) }
  let g : TriRep K cfgP1 →ₗ[TriAlg K] TriRep K cfgS1 :=
    { toFun := fun x => ⟨0, x.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h),
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      map_add' := fun _ _ => TriRep.ext (add_zero 0).symm rfl (add_zero 0).symm
        (add_zero 0).symm (add_zero 0).symm
      map_smul' := fun _ _ => by
        apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
          triRep_s3, triRep_s4]; simp [bmul, cfgP1, cfgS1, mkCfg]) }
  have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
  have hinj : Function.Injective f := fun x y h => TriRep.ext
    ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
    (congrArg (fun z => z.v2) h) (congrArg (fun z => z.v3) h)
      ((x.h4 rfl).trans (y.h4 rfl).symm)
  have hsurj : Function.Surjective g := fun y =>
    ⟨⟨0, y.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h), fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩,
      TriRep.ext (y.h0 rfl).symm rfl (y.h2 rfl).symm (y.h3 rfl).symm (y.h4 rfl).symm⟩
  have hex : ∀ p : TriRep K cfgP1, g p = 0 → ∃ x, f x = p := fun p hp =>
    ⟨⟨0, 0, p.v2, p.v3, 0, fun _ => rfl, fun _ => rfl, (fun h => by cases h),
      (fun h => by cases h), fun _ => rfl⟩,
      TriRep.ext (p.h0 rfl).symm (congrArg (fun z => z.v1) hp).symm rfl rfl
        (p.h4 rfl).symm⟩
  exact ⟨fun hs => ext_vanish_pdim_one (triP2_proj K) (triP1_proj K) f g hc hinj hsurj hex
      (fun φ => ⟨0, fun x => (triP2_hom_zero hs φ x).symm⟩),
    fun Y k => subsingleton_ext_succ_of_ses Y (triP1_proj K) f g hc hinj hsurj hex k
      (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP2_proj K) k)⟩

private lemma triS1S4_ext {K : Type u} [Field K] :
    (∀ {cfg : TriCfg}, cfg.s2 = false → ∀ i : ℕ, 0 < i →
      Subsingleton (Abelian.Ext (ModuleCat.of (TriAlg K) (TriRep K cfgS1 × TriRep K cfgS4))
        (ModuleCat.of (TriAlg K) (TriRep K cfg)) i)) ∧
    (∀ (Y : ModuleCat.{u} (TriAlg K)) (k : ℕ),
      Subsingleton (Abelian.Ext (ModuleCat.of (TriAlg K) (TriRep K cfgS1 × TriRep K cfgS4))
        Y (k + 2))) := by
  let f : TriRep K cfgP2 →ₗ[TriAlg K] TriRep K cfgP1 × TriRep K cfgS4 :=
    { toFun := fun x => (⟨0, 0, x.v2, x.v3, 0, fun _ => rfl, fun _ => rfl,
        (fun h => by cases h), (fun h => by cases h), fun _ => rfl⟩, 0)
      map_add' := fun _ _ => Prod.ext
        (TriRep.ext (add_zero 0).symm (add_zero 0).symm rfl rfl (add_zero 0).symm)
        (add_zero 0).symm
      map_smul' := fun a _ => Prod.ext
        (by
          apply TriRep.ext <;> (
            simp only [RingHom.id_apply, Prod.smul_fst, triRep_s0, triRep_s1, triRep_s2,
              triRep_s3, triRep_s4]
            simp [bmul, cfgP2, cfgP1, mkCfg]))
        (smul_zero a).symm }
  let g : TriRep K cfgP1 × TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfgS1 × TriRep K cfgS4 :=
    { toFun := fun pq => (⟨0, pq.1.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h),
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, pq.2)
      map_add' := fun _ _ => Prod.ext
        (TriRep.ext (add_zero 0).symm rfl (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm)
        rfl
      map_smul' := fun _ _ => Prod.ext
        (by apply TriRep.ext <;> (simp only [RingHom.id_apply, Prod.smul_fst, triRep_s0,
              triRep_s1, triRep_s2, triRep_s3, triRep_s4]; simp [bmul, cfgP1, cfgS1, mkCfg]))
        rfl }
  have hc : ∀ x, g (f x) = 0 := fun _ => Prod.ext (TriRep.ext rfl rfl rfl rfl rfl) rfl
  have hinj : Function.Injective f := fun x y h => by
    have h1 := congrArg Prod.fst h
    exact TriRep.ext ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
      (congrArg (fun z => z.v2) h1) (congrArg (fun z => z.v3) h1)
        ((x.h4 rfl).trans (y.h4 rfl).symm)
  have hsurj : Function.Surjective g := fun yz =>
    ⟨(⟨0, yz.1.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h), fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, yz.2),
      Prod.ext (TriRep.ext (yz.1.h0 rfl).symm rfl (yz.1.h2 rfl).symm (yz.1.h3 rfl).symm
        (yz.1.h4 rfl).symm) rfl⟩
  have hex : ∀ pq, g pq = 0 → ∃ x, f x = pq := fun pq hpq =>
    ⟨⟨0, 0, pq.1.v2, pq.1.v3, 0, fun _ => rfl, fun _ => rfl, (fun h => by cases h),
      (fun h => by cases h), fun _ => rfl⟩,
      Prod.ext (TriRep.ext (pq.1.h0 rfl).symm
        (show pq.1.v1 = 0 from congrArg (fun z => z.v1) (congrArg Prod.fst hpq)).symm rfl rfl
          (pq.1.h4 rfl).symm)
        (show pq.2 = 0 from congrArg Prod.snd hpq).symm⟩
  have hP := projective_prod (triP1_proj K) (triP4_proj K)
  exact ⟨fun hs => ext_vanish_pdim_one (triP2_proj K) hP f g hc hinj hsurj hex
      (fun φ => ⟨0, fun x => (triP2_hom_zero hs φ x).symm⟩),
    fun Y k => subsingleton_ext_succ_of_ses Y hP f g hc hinj hsurj hex k
      (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP2_proj K) k)⟩

/-- Complete vanishing of `Ext^i(M, M)` (`i > 0`) and `Ext^i(M, Y)` (`i > 2`) for all `14`
indecomposable modules `triInd K k` of `TriAlg K`. -/
private lemma triInd_ext_props (K : Type u) [Field K] (k : Fin 14) :
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext (triInd K k) (triInd K k) i)) ∧
    (∀ (Y : ModuleCat.{u} (TriAlg K)) (i : ℕ), 2 < i →
      Subsingleton (Abelian.Ext (triInd K k) Y i)) := by
  fin_cases k
  · -- k = 0: S0 (`0 -> S1 x S4 -> P0 -> S0 -> 0`, pdim 2)
    let f : TriRep K cfgS1 × TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfgP0 :=
      { toFun := fun pq => ⟨0, pq.1.v1, 0, 0, pq.2.v4, fun _ => rfl, (fun h => by cases h),
          fun _ => rfl, fun _ => rfl, (fun h => by cases h)⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm rfl (add_zero 0).symm
          (add_zero 0).symm rfl
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (
            simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
              triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
            simp [bmul, cfgS1, cfgS4, cfgP0, mkCfg]) }
    let g : TriRep K cfgP0 →ₗ[TriAlg K] TriRep K cfgS0 :=
      { toFun := fun x => ⟨x.v0, 0, 0, 0, 0, (fun h => by cases h), fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext rfl (add_zero 0).symm (add_zero 0).symm
          (add_zero 0).symm (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgP0, cfgS0, mkCfg]) }
    have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
    have hinj : Function.Injective f := fun p q h => Prod.ext
      (TriRep.ext ((p.1.h0 rfl).trans (q.1.h0 rfl).symm)
        (congrArg (fun z => z.v1) h)
        ((p.1.h2 rfl).trans (q.1.h2 rfl).symm) ((p.1.h3 rfl).trans (q.1.h3 rfl).symm)
        ((p.1.h4 rfl).trans (q.1.h4 rfl).symm))
      (TriRep.ext ((p.2.h0 rfl).trans (q.2.h0 rfl).symm) ((p.2.h1 rfl).trans (q.2.h1 rfl).symm)
        ((p.2.h2 rfl).trans (q.2.h2 rfl).symm) ((p.2.h3 rfl).trans (q.2.h3 rfl).symm)
        (congrArg (fun z => z.v4) h))
    have hsurj : Function.Surjective g := fun y =>
      ⟨⟨y.v0, 0, 0, 0, 0, (fun h => by cases h), fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl⟩,
        TriRep.ext rfl (y.h1 rfl).symm (y.h2 rfl).symm (y.h3 rfl).symm (y.h4 rfl).symm⟩
    have hex : ∀ p, g p = 0 → ∃ x, f x = p := fun p hp =>
      ⟨(⟨0, p.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h), fun _ => rfl, fun _ => rfl,
          fun _ => rfl⟩,
        ⟨0, 0, 0, 0, p.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h)⟩),
        TriRep.ext (congrArg (fun z => z.v0) hp).symm rfl (p.h2 rfl).symm
          (p.h3 rfl).symm rfl⟩
    refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
    · match i, hi with
      | 1, _ =>
        exact subsingleton_ext_one_of_ses (triP0_proj K) f g hc hinj hsurj hex fun φ =>
          ⟨0, fun pq => by
            have hdecomp : pq = (pq.1, 0) + (0, pq.2) :=
              Prod.ext (add_zero pq.1).symm (zero_add pq.2).symm
            have h1 : φ (pq.1, 0) = 0 :=
              triS1_hom_zero (cfg := cfgS0) rfl (φ.comp (LinearMap.inl (TriAlg K) _ _)) pq.1
            have h2 : φ (0, pq.2) = 0 :=
              triS4_hom_zero (cfg := cfgS0) rfl (φ.comp (LinearMap.inr (TriAlg K) _ _)) pq.2
            change (0 : TriRep K cfgS0) = φ pq
            exact ((congrArg φ hdecomp).trans (by rw [map_add, h1, h2, add_zero]; rfl)).symm⟩
      | n + 2, _ =>
        exact subsingleton_ext_succ_of_ses _ (triP0_proj K) f g hc hinj hsurj hex n
          (triS1S4_ext.1 (cfg := cfgS0) rfl (n + 1) (by omega))
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 3 := ⟨i - 3, by omega⟩
      exact subsingleton_ext_succ_of_ses Y (triP0_proj K) f g hc hinj hsurj hex (n + 1)
        (triS1S4_ext.2 Y n)
  · exact ⟨triS1_ext.1 rfl, fun Y i hi => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩; exact triS1_ext.2 Y n⟩
  · -- k = 2: S2 (`0 -> S3 -> P2 -> S2 -> 0`, pdim 2)
    let f : TriRep K cfgS3 →ₗ[TriAlg K] TriRep K cfgP2 :=
      { toFun := fun x => ⟨0, 0, 0, x.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h), fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
          rfl (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgS3, cfgP2, mkCfg]) }
    let g : TriRep K cfgP2 →ₗ[TriAlg K] TriRep K cfgS2 :=
      { toFun := fun x => ⟨0, 0, x.v2, 0, 0, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h), fun _ => rfl, fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm rfl
          (add_zero 0).symm (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgP2, cfgS2, mkCfg]) }
    have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
    have hinj : Function.Injective f := fun x y h => TriRep.ext
      ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
      ((x.h2 rfl).trans (y.h2 rfl).symm) (congrArg (fun z => z.v3) h)
        ((x.h4 rfl).trans (y.h4 rfl).symm)
    have hsurj : Function.Surjective g := fun y =>
      ⟨⟨0, 0, y.v2, 0, 0, fun _ => rfl, fun _ => rfl, (fun h => by cases h),
        fun _ => rfl, fun _ => rfl⟩,
        TriRep.ext (y.h0 rfl).symm (y.h1 rfl).symm rfl (y.h3 rfl).symm (y.h4 rfl).symm⟩
    have hex : ∀ p, g p = 0 → ∃ x, f x = p := fun p hp =>
      ⟨⟨0, 0, 0, p.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        (fun h => by cases h), fun _ => rfl⟩,
        TriRep.ext (p.h0 rfl).symm (p.h1 rfl).symm
          (congrArg (fun z => z.v2) hp).symm rfl (p.h4 rfl).symm⟩
    refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
    · match i, hi with
      | 1, _ =>
        exact subsingleton_ext_one_of_ses (triP2_proj K) f g hc hinj hsurj hex
          fun φ => ⟨0, fun x => (triS3_hom_zero rfl φ x).symm⟩
      | n + 2, _ =>
        exact subsingleton_ext_succ_of_ses _ (triP2_proj K) f g hc hinj hsurj hex n
          (triS3_ext.1 rfl (n + 1) (by omega))
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 3 := ⟨i - 3, by omega⟩
      exact subsingleton_ext_succ_of_ses Y (triP2_proj K) f g hc hinj hsurj hex (n + 1)
        (triS3_ext.2 Y n)
  · exact ⟨triS3_ext.1 rfl, fun Y i hi => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩; exact triS3_ext.2 Y n⟩
  · exact ⟨fun i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (triP4_proj K) n,
      fun Y i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP4_proj K) n⟩
  · -- k = 5: M01 (`0 -> S4 -> P0 -> M01 -> 0`, pdim 1)
    let f : TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfgP0 :=
      { toFun := fun x => ⟨0, 0, 0, 0, x.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, (fun h => by cases h)⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
          (add_zero 0).symm rfl
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgS4, cfgP0, mkCfg]) }
    let g : TriRep K cfgP0 →ₗ[TriAlg K] TriRep K cfgM01 :=
      { toFun := fun x => ⟨x.v0, x.v1, 0, 0, 0, (fun h => by cases h),
          (fun h => by cases h), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext rfl rfl (add_zero 0).symm (add_zero 0).symm
          (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgP0, cfgM01, mkCfg]) }
    have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
    have hinj : Function.Injective f := fun x y h => TriRep.ext
      ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
      ((x.h2 rfl).trans (y.h2 rfl).symm) ((x.h3 rfl).trans (y.h3 rfl).symm)
        (congrArg (fun z => z.v4) h)
    have hsurj : Function.Surjective g := fun y =>
      ⟨⟨y.v0, y.v1, 0, 0, 0, (fun h => by cases h), (fun h => by cases h),
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
        TriRep.ext rfl rfl (y.h2 rfl).symm (y.h3 rfl).symm (y.h4 rfl).symm⟩
    have hex : ∀ p, g p = 0 → ∃ x, f x = p := fun p hp =>
      ⟨⟨0, 0, 0, 0, p.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        (fun h => by cases h)⟩,
        TriRep.ext (congrArg (fun z => z.v0) hp).symm
          (congrArg (fun z => z.v1) hp).symm
          (p.h2 rfl).symm (p.h3 rfl).symm rfl⟩
    exact ⟨ext_vanish_pdim_one (triP4_proj K) (triP0_proj K) f g hc hinj hsurj hex
        fun φ => ⟨0, fun x => (triS4_hom_zero rfl φ x).symm⟩,
      fun Y i hi => by
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
        exact subsingleton_ext_succ_of_ses Y (triP0_proj K) f g hc hinj hsurj hex n
          (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP4_proj K) n)⟩
  · -- k = 6: M12 (`0 -> S3 -> P1 -> M12 -> 0`, pdim 2)
    let f : TriRep K cfgS3 →ₗ[TriAlg K] TriRep K cfgP1 :=
      { toFun := fun x => ⟨0, 0, 0, x.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h), fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
          rfl (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgS3, cfgP1, mkCfg]) }
    let g : TriRep K cfgP1 →ₗ[TriAlg K] TriRep K cfgM12 :=
      { toFun := fun x => ⟨0, x.v1, x.v2, 0, 0, fun _ => rfl, (fun h => by cases h),
          (fun h => by cases h), fun _ => rfl, fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm rfl rfl (add_zero 0).symm
          (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgP1, cfgM12, mkCfg]) }
    have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
    have hinj : Function.Injective f := fun x y h => TriRep.ext
      ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
      ((x.h2 rfl).trans (y.h2 rfl).symm) (congrArg (fun z => z.v3) h)
        ((x.h4 rfl).trans (y.h4 rfl).symm)
    have hsurj : Function.Surjective g := fun y =>
      ⟨⟨0, y.v1, y.v2, 0, 0, fun _ => rfl, (fun h => by cases h), (fun h => by cases h),
        fun _ => rfl, fun _ => rfl⟩,
        TriRep.ext (y.h0 rfl).symm rfl rfl (y.h3 rfl).symm (y.h4 rfl).symm⟩
    have hex : ∀ p, g p = 0 → ∃ x, f x = p := fun p hp =>
      ⟨⟨0, 0, 0, p.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl, (fun h => by cases h),
        fun _ => rfl⟩,
        TriRep.ext (p.h0 rfl).symm (congrArg (fun z => z.v1) hp).symm
          (congrArg (fun z => z.v2) hp).symm
          rfl (p.h4 rfl).symm⟩
    refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
    · match i, hi with
      | 1, _ =>
        exact subsingleton_ext_one_of_ses (triP1_proj K) f g hc hinj hsurj hex
          fun φ => ⟨0, fun x => (triS3_hom_zero rfl φ x).symm⟩
      | n + 2, _ =>
        exact subsingleton_ext_succ_of_ses _ (triP1_proj K) f g hc hinj hsurj hex n
          (triS3_ext.1 rfl (n + 1) (by omega))
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
      exact subsingleton_ext_succ_of_ses Y (triP1_proj K) f g hc hinj hsurj hex (n + 1)
        (triS3_ext.2 Y n)
  · exact ⟨fun i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (triP2_proj K) n,
      fun Y i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP2_proj K) n⟩
  · exact ⟨fun i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (triP3_proj K) n,
      fun Y i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP3_proj K) n⟩
  · -- k = 9: M04 (`0 -> S1 -> P0 -> M04 -> 0`, pdim 2)
    let f : TriRep K cfgS1 →ₗ[TriAlg K] TriRep K cfgP0 :=
      { toFun := fun x => ⟨0, x.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h),
          fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        map_add' := fun _ _ => TriRep.ext (add_zero 0).symm rfl (add_zero 0).symm
          (add_zero 0).symm (add_zero 0).symm
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgS1, cfgP0, mkCfg]) }
    let g : TriRep K cfgP0 →ₗ[TriAlg K] TriRep K cfgM04 :=
      { toFun := fun x => ⟨x.v0, 0, 0, 0, x.v4, (fun h => by cases h), fun _ => rfl,
          fun _ => rfl, fun _ => rfl, (fun h => by cases h)⟩
        map_add' := fun _ _ => TriRep.ext rfl (add_zero 0).symm (add_zero 0).symm
          (add_zero 0).symm rfl
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2,
            triRep_s3, triRep_s4]; simp [bmul, cfgP0, cfgM04, mkCfg]) }
    have hc : ∀ x, g (f x) = 0 := fun _ => TriRep.ext rfl rfl rfl rfl rfl
    have hinj : Function.Injective f := fun x y h => TriRep.ext
      ((x.h0 rfl).trans (y.h0 rfl).symm) (congrArg (fun z => z.v1) h)
      ((x.h2 rfl).trans (y.h2 rfl).symm) ((x.h3 rfl).trans (y.h3 rfl).symm)
      ((x.h4 rfl).trans (y.h4 rfl).symm)
    have hsurj : Function.Surjective g := fun y =>
      ⟨⟨y.v0, 0, 0, 0, y.v4, (fun h => by cases h), fun _ => rfl, fun _ => rfl,
        fun _ => rfl, (fun h => by cases h)⟩,
        TriRep.ext rfl (y.h1 rfl).symm (y.h2 rfl).symm (y.h3 rfl).symm rfl⟩
    have hex : ∀ p, g p = 0 → ∃ x, f x = p := fun p hp =>
      ⟨⟨0, p.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h), fun _ => rfl,
        fun _ => rfl, fun _ => rfl⟩,
        TriRep.ext (congrArg (fun z => z.v0) hp).symm rfl (p.h2 rfl).symm
          (p.h3 rfl).symm
          (congrArg (fun z => z.v4) hp).symm⟩
    refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
    · match i, hi with
      | 1, _ =>
        exact subsingleton_ext_one_of_ses (triP0_proj K) f g hc hinj hsurj hex
          fun φ => ⟨0, fun x => (triS1_hom_zero rfl φ x).symm⟩
      | n + 2, _ =>
        exact subsingleton_ext_succ_of_ses _ (triP0_proj K) f g hc hinj hsurj hex n
          (triS1_ext.1 rfl (n + 1) (by omega))
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
      exact subsingleton_ext_succ_of_ses Y (triP0_proj K) f g hc hinj hsurj hex (n + 1)
        (triS1_ext.2 Y n)
  · exact ⟨fun i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (triP0_proj K) n,
      fun Y i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP0_proj K) n⟩
  · exact ⟨fun i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ _ (triP1_proj K) n,
      fun Y i hi => by obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩; exact
        @Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP1_proj K) n⟩
  · -- k = 12: M043 (`0 -> S1 x S4 -> P0 x P3 -> M043 -> 0`, pdim 2, surjective restriction)
    let f : TriRep K cfgS1 × TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfgP0 × TriRep K cfgP3 :=
      { toFun := fun pq =>
          (⟨0, pq.1.v1, 0, 0, pq.2.v4, fun _ => rfl, (fun h => by cases h),
              fun _ => rfl, fun _ => rfl, (fun h => by cases h)⟩,
            ⟨0, 0, 0, 0, pq.2.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
              fun _ => rfl, (fun h => by cases h)⟩)
        map_add' := fun _ _ => Prod.ext
          (TriRep.ext (add_zero 0).symm rfl (add_zero 0).symm (add_zero 0).symm rfl)
          (TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl)
        map_smul' := fun _ _ => Prod.ext
          (by apply TriRep.ext <;> (
   simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
     triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
   simp [bmul, cfgS1, cfgS4, cfgP0, mkCfg]))
          (by apply TriRep.ext <;> (
   simp only [RingHom.id_apply, Prod.smul_snd,
     triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
   simp [bmul, cfgS4, cfgP3, mkCfg])) }
    let g : TriRep K cfgP0 × TriRep K cfgP3 →ₗ[TriAlg K] TriRep K cfgM043 :=
      { toFun := fun pq => ⟨pq.1.v0, 0, 0, -pq.2.v3, pq.1.v4 - pq.2.v4,
          (fun h => by cases h), fun _ => rfl, fun _ => rfl,
          (fun h => by cases h), (fun h => by cases h)⟩
        map_add' := fun p q => TriRep.ext rfl (add_zero 0).symm (add_zero 0).symm
          (by change -(p.2.v3 + q.2.v3) = -p.2.v3 + -q.2.v3; ring)
          (by change (p.1.v4 + q.1.v4) - (p.2.v4 + q.2.v4) =
                (p.1.v4 - p.2.v4) + (q.1.v4 - q.2.v4); ring)
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (
            simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
              triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
            simp only [bmul, cfgP0, cfgP3, cfgM043, mkCfg, Bool.false_and, ↓reduceIte,
            Bool.false_eq_true, add_zero]; try ring) }
    have hc : ∀ pq, g (f pq) = 0 := fun pq =>
      TriRep.ext rfl rfl rfl neg_zero (sub_self pq.2.v4)
    have hinj : Function.Injective f := fun p q h => Prod.ext
      (TriRep.ext ((p.1.h0 rfl).trans (q.1.h0 rfl).symm)
        (congrArg (fun z => z.v1) (congrArg Prod.fst h))
        ((p.1.h2 rfl).trans (q.1.h2 rfl).symm) ((p.1.h3 rfl).trans (q.1.h3 rfl).symm)
        ((p.1.h4 rfl).trans (q.1.h4 rfl).symm))
      (TriRep.ext ((p.2.h0 rfl).trans (q.2.h0 rfl).symm) ((p.2.h1 rfl).trans (q.2.h1 rfl).symm)
        ((p.2.h2 rfl).trans (q.2.h2 rfl).symm) ((p.2.h3 rfl).trans (q.2.h3 rfl).symm)
        (congrArg (fun z => z.v4) (congrArg Prod.snd h)))
    have hsurj : Function.Surjective g := fun y =>
      ⟨(⟨y.v0, 0, 0, 0, y.v4, (fun h => by cases h), fun _ => rfl, fun _ => rfl,
          fun _ => rfl, (fun h => by cases h)⟩,
        ⟨0, 0, 0, -y.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h), fun _ => rfl⟩),
        TriRep.ext rfl (y.h1 rfl).symm (y.h2 rfl).symm (neg_neg y.v3) (sub_zero y.v4)⟩
    have hex : ∀ pq, g pq = 0 → ∃ x, f x = pq := fun pq hpq =>
      ⟨(⟨0, pq.1.v1, 0, 0, 0, fun _ => rfl, (fun h => by cases h), fun _ => rfl,
          fun _ => rfl, fun _ => rfl⟩,
        ⟨0, 0, 0, 0, pq.2.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, (fun h => by cases h)⟩),
        Prod.ext
          (TriRep.ext (congrArg (fun z => z.v0) hpq).symm rfl (pq.1.h2 rfl).symm
            (pq.1.h3 rfl).symm
            (sub_eq_zero.mp (show pq.1.v4 - pq.2.v4 = 0 from congrArg (fun z => z.v4) hpq)).symm)
          (TriRep.ext (pq.2.h0 rfl).symm (pq.2.h1 rfl).symm (pq.2.h2 rfl).symm
            (neg_eq_zero.mp (show -pq.2.v3 = 0 from congrArg (fun z => z.v3) hpq)).symm rfl)⟩
    have hP := projective_prod (triP0_proj K) (triP3_proj K)
    refine ⟨fun i hi => ?_, fun Y i hi => ?_⟩
    · match i, hi with
      | 1, _ =>
        refine subsingleton_ext_one_of_ses hP f g hc hinj hsurj hex fun φ => ?_
        change ∃ ψ : _ →ₗ[_] TriRep K cfgM043, ∀ x, ψ (f x) = (φ : _ →ₗ[_] TriRep K cfgM043) x
        let c : K := (φ (0, triVec K cfgS4 4)).v4
        let ψ : TriRep K cfgP0 × TriRep K cfgP3 →ₗ[TriAlg K] TriRep K cfgM043 :=
          { toFun := fun pq => ⟨0, 0, 0, pq.2.v3 * c, pq.2.v4 * c, fun _ => rfl,
              fun _ => rfl, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
            map_add' := fun p q => TriRep.ext (add_zero 0).symm (add_zero 0).symm
              (add_zero 0).symm (add_mul p.2.v3 q.2.v3 c) (add_mul p.2.v4 q.2.v4 c)
            map_smul' := fun _ _ => by
              apply TriRep.ext <;> (
                simp only [RingHom.id_apply, Prod.smul_snd, triRep_s0,
                  triRep_s1, triRep_s2, triRep_s3, triRep_s4]
                simp only [bmul, cfgP3, cfgM043, mkCfg, Bool.false_and, ↓reduceIte,
                Bool.false_eq_true, mul_zero, add_zero]; try ring) }
        refine ⟨ψ, fun pq => ?_⟩
        have h1 : φ (pq.1, 0) = 0 :=
          triS1_hom_zero (cfg := cfgM043) rfl (φ.comp (LinearMap.inl (TriAlg K) _ _)) pq.1
        have he4 : φ (0, triVec K cfgS4 4) =
            ⟨0, 0, 0, 0, c, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
              (fun h => by cases h)⟩ := by
          have hid : triIdem K 4 • ((0, triVec K cfgS4 4) : TriRep K cfgS1 × TriRep K cfgS4) =
              (0, triVec K cfgS4 4) := Prod.ext (smul_zero _)
            (by
              apply TriRep.ext <;> (
                simp only [Prod.smul_snd, triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
                simp [triIdem, triVec, cfgS4, mkCfg, bmul]))
          have hm := φ.map_smul (triIdem K 4) (0, triVec K cfgS4 4)
          rw [hid] at hm; rw [hm]
          exact TriRep.ext (by simp [triRep_s0, triIdem, bmul_zero])
            (by simp [triRep_s1, triIdem, bmul_zero]) (by simp [triRep_s2, triIdem, bmul_zero])
            (by simp [triRep_s3, triIdem, bmul_zero])
            (by rw [triRep_s4]; simp only [triIdem, one_mul, zero_mul, bmul_zero, add_zero]; rfl)
        have hq2 : pq.2 = algebraMap K (TriAlg K) pq.2.v4 • triVec K cfgS4 4 := by
          rw [triRep_smul_alg]
          exact TriRep.ext (by simp [triVec, pq.2.h0 rfl]) (by simp [triVec, pq.2.h1 rfl])
            (by simp [triVec, pq.2.h2 rfl]) (by simp [triVec, pq.2.h3 rfl])
            (by simp [triVec, cfgS4, mkCfg, bmul])
        have hpq : pq = (pq.1, 0) + algebraMap K (TriAlg K) pq.2.v4 • (0, triVec K cfgS4 4) :=
          Prod.ext (by change pq.1 = pq.1 + algebraMap K (TriAlg K) pq.2.v4 • 0
                       rw [smul_zero, add_zero])
            (by change pq.2 = 0 + algebraMap K (TriAlg K) pq.2.v4 • triVec K cfgS4 4
                rw [zero_add]; exact hq2)
        conv_rhs => rw [hpq, map_add, h1, zero_add, map_smul, he4, triRep_smul_alg]
        exact TriRep.ext (mul_zero _).symm (mul_zero _).symm (mul_zero _).symm
          (by change 0 * c = pq.2.v4 * 0; ring) rfl
      | n + 2, _ =>
        exact subsingleton_ext_succ_of_ses _ hP f g hc hinj hsurj hex n
          (triS1S4_ext.1 (cfg := cfgM043) rfl (n + 1) (by omega))
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 3 := ⟨i - 3, by omega⟩
      exact subsingleton_ext_succ_of_ses Y hP f g hc hinj hsurj hex (n + 1)
        (triS1S4_ext.2 Y n)
  · -- k = 13: M1043 (`0 -> S4 -> P0 x P3 -> M1043 -> 0`, pdim 1, surjective restriction)
    let f : TriRep K cfgS4 →ₗ[TriAlg K] TriRep K cfgP0 × TriRep K cfgP3 :=
      { toFun := fun x =>
          (⟨0, 0, 0, 0, x.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
              fun _ => rfl, (fun h => by cases h)⟩,
            ⟨0, 0, 0, 0, x.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl,
              fun _ => rfl, (fun h => by cases h)⟩)
        map_add' := fun _ _ => Prod.ext
          (TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl)
          (TriRep.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl)
        map_smul' := fun _ _ => Prod.ext
          (by
            apply TriRep.ext <;> (
              simp only [RingHom.id_apply, Prod.smul_fst, triRep_s0, triRep_s1, triRep_s2,
                triRep_s3, triRep_s4]
              simp [bmul, cfgS4, cfgP0, mkCfg]))
          (by
            apply TriRep.ext <;> (
              simp only [RingHom.id_apply, Prod.smul_snd, triRep_s0, triRep_s1, triRep_s2,
                triRep_s3, triRep_s4]
              simp [bmul, cfgS4, cfgP3, mkCfg])) }
    let g : TriRep K cfgP0 × TriRep K cfgP3 →ₗ[TriAlg K] TriRep K cfgM1043 :=
      { toFun := fun pq => ⟨pq.1.v0, pq.1.v1, 0, -pq.2.v3, pq.1.v4 - pq.2.v4,
          (fun h => by cases h), (fun h => by cases h), fun _ => rfl,
          (fun h => by cases h), (fun h => by cases h)⟩
        map_add' := fun p q => TriRep.ext rfl rfl (add_zero 0).symm
          (by change -(p.2.v3 + q.2.v3) = -p.2.v3 + -q.2.v3; ring)
          (by change (p.1.v4 + q.1.v4) - (p.2.v4 + q.2.v4) =
                (p.1.v4 - p.2.v4) + (q.1.v4 - q.2.v4); ring)
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (
            simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
              triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
            simp only [bmul, cfgP0, cfgP3, cfgM1043, mkCfg, Bool.false_and, ↓reduceIte,
            Bool.false_eq_true, add_zero]; try ring) }
    have hc : ∀ x, g (f x) = 0 := fun x =>
      TriRep.ext rfl rfl rfl neg_zero (sub_self x.v4)
    have hinj : Function.Injective f := fun x y h => TriRep.ext
      ((x.h0 rfl).trans (y.h0 rfl).symm) ((x.h1 rfl).trans (y.h1 rfl).symm)
      ((x.h2 rfl).trans (y.h2 rfl).symm) ((x.h3 rfl).trans (y.h3 rfl).symm)
      (congrArg (fun z => z.v4) (congrArg Prod.fst h))
    have hsurj : Function.Surjective g := fun y =>
      ⟨(⟨y.v0, y.v1, 0, 0, y.v4, (fun h => by cases h), (fun h => by cases h),
          fun _ => rfl, fun _ => rfl, (fun h => by cases h)⟩,
        ⟨0, 0, 0, -y.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h), fun _ => rfl⟩),
        TriRep.ext rfl rfl (y.h2 rfl).symm (neg_neg y.v3) (sub_zero y.v4)⟩
    have hex : ∀ pq, g pq = 0 → ∃ x, f x = pq := fun pq hpq =>
      ⟨⟨0, 0, 0, 0, pq.2.v4, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        (fun h => by cases h)⟩,
        Prod.ext
          (TriRep.ext (congrArg (fun z => z.v0) hpq).symm
            (congrArg (fun z => z.v1) hpq).symm
            (pq.1.h2 rfl).symm (pq.1.h3 rfl).symm
            (sub_eq_zero.mp (show pq.1.v4 - pq.2.v4 = 0 from congrArg (fun z => z.v4) hpq)).symm)
          (TriRep.ext (pq.2.h0 rfl).symm (pq.2.h1 rfl).symm (pq.2.h2 rfl).symm
            (neg_eq_zero.mp (show -pq.2.v3 = 0 from congrArg (fun z => z.v3) hpq)).symm rfl)⟩
    have hP := projective_prod (triP0_proj K) (triP3_proj K)
    refine ⟨ext_vanish_pdim_one (triP4_proj K) hP f g hc hinj hsurj hex fun φ => ?_,
      fun Y i hi => by
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
        exact subsingleton_ext_succ_of_ses Y hP f g hc hinj hsurj hex n
          (@Abelian.Ext.subsingleton_of_projective _ _ _ _ _ Y (triP4_proj K) n)⟩
    change ∃ ψ : _ →ₗ[_] TriRep K cfgM1043, ∀ x, ψ (f x) = (φ : _ →ₗ[_] TriRep K cfgM1043) x
    let c : K := (φ (triVec K cfgS4 4)).v4
    let ψ : TriRep K cfgP0 × TriRep K cfgP3 →ₗ[TriAlg K] TriRep K cfgM1043 :=
      { toFun := fun pq => ⟨0, 0, 0, pq.2.v3 * c, pq.2.v4 * c, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
        map_add' := fun p q => TriRep.ext (add_zero 0).symm (add_zero 0).symm
          (add_zero 0).symm (add_mul p.2.v3 q.2.v3 c) (add_mul p.2.v4 q.2.v4 c)
        map_smul' := fun _ _ => by
          apply TriRep.ext <;> (
            simp only [RingHom.id_apply, Prod.smul_snd, triRep_s0,
              triRep_s1, triRep_s2, triRep_s3, triRep_s4]
            simp only [bmul, cfgP3, cfgM1043, mkCfg, Bool.false_and, ↓reduceIte,
            Bool.false_eq_true, mul_zero, add_zero]; try ring) }
    refine ⟨ψ, fun x => ?_⟩
    have he4 : φ (triVec K cfgS4 4) =
        ⟨0, 0, 0, 0, c, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          (fun h => by cases h)⟩ := by
      have hid : triIdem K 4 • triVec K cfgS4 4 = triVec K cfgS4 4 := by
        apply TriRep.ext <;> (
          simp only [triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
          simp [triIdem, triVec, cfgS4, mkCfg, bmul])
      have hm := φ.map_smul (triIdem K 4) (triVec K cfgS4 4)
      rw [hid] at hm; rw [hm]
      exact TriRep.ext (by simp [triRep_s0, triIdem, bmul_zero])
        (by simp [triRep_s1, triIdem, bmul_zero]) (by simp [triRep_s2, triIdem, bmul_zero])
        (by simp [triRep_s3, triIdem, bmul_zero])
        (by rw [triRep_s4]; simp only [triIdem, one_mul, zero_mul, bmul_zero, add_zero]; rfl)
    have hx : x = algebraMap K (TriAlg K) x.v4 • triVec K cfgS4 4 := by
      rw [triRep_smul_alg]
      exact TriRep.ext (by simp [triVec, x.h0 rfl]) (by simp [triVec, x.h1 rfl])
        (by simp [triVec, x.h2 rfl]) (by simp [triVec, x.h3 rfl])
        (by simp [triVec, cfgS4, mkCfg, bmul])
    conv_rhs => rw [hx, map_smul, he4, triRep_smul_alg]
    exact TriRep.ext (mul_zero _).symm (mul_zero _).symm (mul_zero _).symm
      (by change 0 * c = x.v4 * 0; ring) rfl

/-- Helper constructing a `TriAlg K`-linear retract `ι : TriRep K cfg -> M`, `π : M -> TriRep K cfg`
from five vectors `w0..w4 : M` and five `K`-linear functionals `φ0..φ4 : M -> K` matching `cfg`. -/
private lemma tri_mk_retract {K : Type u} [Field K] {M : ModuleCat.{u} (TriAlg K)}
    (hM : Indecomposable M) (k : Fin 14)
    (w0 w1 w2 w3 w4 : M)
    (hw0 : triIdem K 0 • w0 = w0) (hw1 : triIdem K 1 • w1 = w1)
    (hw2 : triIdem K 2 • w2 = w2) (hw3 : triIdem K 3 • w3 = w3) (hw4 : triIdem K 4 • w4 = w4)
    (hwa : triA K • w0 = if (triCfg k).sa then w1 else 0)
    (hwb : triB K • w1 = if (triCfg k).sb then w2 else 0)
    (hwc : triC K • w2 = if (triCfg k).sc then w3 else 0)
    (hwd : triD K • w3 = if (triCfg k).sd then w4 else 0)
    (hwe : triE K • w0 = if (triCfg k).se then w4 else 0)
    (hwcb : triCB K • w1 = if (triCfg k).sb && (triCfg k).sc then w3 else 0)
    (φ0 φ1 φ2 φ3 φ4 : KView K M →ₗ[K] K)
    (hφ0_s : (triCfg k).s0 = false → φ0 = 0)
    (hφ1_s : (triCfg k).s1 = false → φ1 = 0)
    (hφ2_s : (triCfg k).s2 = false → φ2 = 0)
    (hφ3_s : (triCfg k).s3 = false → φ3 = 0)
    (hφ4_s : (triCfg k).s4 = false → φ4 = 0)
    (hφ0 : ∀ x : M, φ0 ⟨triIdem K 0 • x⟩ = φ0 ⟨x⟩)
    (hφ1 : ∀ x : M, φ1 ⟨triIdem K 1 • x⟩ = φ1 ⟨x⟩)
    (hφ2 : ∀ x : M, φ2 ⟨triIdem K 2 • x⟩ = φ2 ⟨x⟩)
    (hφ3 : ∀ x : M, φ3 ⟨triIdem K 3 • x⟩ = φ3 ⟨x⟩)
    (hφ4 : ∀ x : M, φ4 ⟨triIdem K 4 • x⟩ = φ4 ⟨x⟩)
    (hφa : ∀ x : M, φ1 ⟨triA K • x⟩ = bmul (triCfg k).sa (φ0 ⟨x⟩))
    (hφb : ∀ x : M, φ2 ⟨triB K • x⟩ = bmul (triCfg k).sb (φ1 ⟨x⟩))
    (hφc : ∀ x : M, φ3 ⟨triC K • x⟩ = bmul (triCfg k).sc (φ2 ⟨x⟩))
    (hφd : ∀ x : M, φ4 ⟨triD K • x⟩ = bmul (triCfg k).sd (φ3 ⟨x⟩))
    (hφe : ∀ x : M, φ4 ⟨triE K • x⟩ = bmul (triCfg k).se (φ0 ⟨x⟩))
    (hφcb : ∀ x : M, φ3 ⟨triCB K • x⟩ = bmul ((triCfg k).sb && (triCfg k).sc) (φ1 ⟨x⟩))
    (hd0 : (triCfg k).s0 = true → φ0 ⟨w0⟩ = 1)
    (hd1 : (triCfg k).s1 = true → φ1 ⟨w1⟩ = 1)
    (hd2 : (triCfg k).s2 = true → φ2 ⟨w2⟩ = 1)
    (hd3 : (triCfg k).s3 = true → φ3 ⟨w3⟩ = 1)
    (hd4 : (triCfg k).s4 = true → φ4 ⟨w4⟩ = 1) :
    Nonempty (M ≅ triInd K k) := by
  let cfg := triCfg k
  have hmul : ∀ (p q : TriAlg K) (y : M), p • (q • y) = (p * q) • y :=
    fun p q y => (mul_smul p q y).symm
  have hdec : ∀ x : TriAlg K,
      x = algebraMap K (TriAlg K) x.e0 * triIdem K 0 + algebraMap K (TriAlg K) x.e1 * triIdem K 1 +
        algebraMap K (TriAlg K) x.e2 * triIdem K 2 + algebraMap K (TriAlg K) x.e3 * triIdem K 3 +
        algebraMap K (TriAlg K) x.e4 * triIdem K 4 + algebraMap K (TriAlg K) x.a * triA K +
        algebraMap K (TriAlg K) x.b * triB K + algebraMap K (TriAlg K) x.c * triC K +
        algebraMap K (TriAlg K) x.d * triD K + algebraMap K (TriAlg K) x.e * triE K +
        algebraMap K (TriAlg K) x.cb * triCB K := fun x => by
    apply TriAlg.ext <;>
      simp [tri_algebraMap, triIdem, triA, triB, triC, triD, triE, triCB, tri_mul_eq, tri_add_eq]
  have horth : ∀ (i j : Fin 5) (y : M), i ≠ j →
      triIdem K i • y = y → triIdem K j • y = 0 := fun i j y hij hy => by
    rw [← hy, hmul, (triAlg_strictly_triangular K).2.2.2.1 j i hij.symm, zero_smul]
  have hkill : ∀ (p : TriAlg K) (i : Fin 5) (y : M), p * triIdem K i = 0 →
      triIdem K i • y = y → p • y = 0 := fun p i y hp hy => by
    rw [← hy, hmul, hp, zero_smul]
  have hφ_orth : ∀ (φ : KView K M →ₗ[K] K)
      (i : Fin 5) (p : TriAlg K) (y : M),
      (∀ z : M, φ ⟨triIdem K i • z⟩ = φ ⟨z⟩) → triIdem K i * p = 0 → φ ⟨p • y⟩ = 0 := by
    intro φ i p y hφi hp
    rw [← hφi (p • y), hmul, hp, zero_smul, kView_zero, map_zero]
  have hsc : ∀ (r : K) (p : TriAlg K) (y : M),
      (algebraMap K (TriAlg K) r * p) • y = algebraMap K (TriAlg K) r • (p • y) := fun r p y =>
        mul_smul _ _ _
  have hcomm : ∀ (p : TriAlg K) (r : K) (y : M),
      p • (algebraMap K (TriAlg K) r • y) = algebraMap K (TriAlg K) r • (p • y) := fun p r y => by
    rw [hmul, ← Algebra.commutes, mul_smul]
  have hbm_smul : ∀ (b : Bool) (r : K) (w : M),
      algebraMap K (TriAlg K) (bmul b r) • w =
        algebraMap K (TriAlg K) r • (if b then w else 0) := by
    intro b r w; cases b <;> simp [bmul]
  have hbm_keep : ∀ (b : Bool) (r s : K), (b = false → s = 0) →
      bmul b (r * s) = r * s := by intro b r s hs; cases b <;> simp [bmul, hs]
  let ι : TriRep K cfg →ₗ[TriAlg K] M :=
    { toFun := fun m =>
        algebraMap K (TriAlg K) m.v0 • w0 + algebraMap K (TriAlg K) m.v1 • w1 +
          algebraMap K (TriAlg K) m.v2 • w2 +
          algebraMap K (TriAlg K) m.v3 • w3 + algebraMap K (TriAlg K) m.v4 • w4
      map_add' := fun m₁ m₂ => by
        change algebraMap K (TriAlg K) (m₁.v0 + m₂.v0) • w0 + algebraMap K (TriAlg K) (m₁.v1 +
          m₂.v1) • w1 +
          algebraMap K (TriAlg K) (m₁.v2 + m₂.v2) • w2 + algebraMap K (TriAlg K) (m₁.v3 +
            m₂.v3) • w3 +
          algebraMap K (TriAlg K) (m₁.v4 + m₂.v4) • w4 = _
        simp only [map_add, add_smul]; abel
      map_smul' := fun x m => by
        have hact0 : x • w0 = algebraMap K (TriAlg K) x.e0 • w0 +
            algebraMap K (TriAlg K) x.a • (if cfg.sa then w1 else 0) +
            algebraMap K (TriAlg K) x.e • (if cfg.se then w4 else 0) := by
          conv_lhs => rw [hdec x]
          simp only [add_smul, hsc, hw0, hwa, hwe,
            horth 0 1 w0 (by omega) hw0, horth 0 2 w0 (by omega) hw0,
            horth 0 3 w0 (by omega) hw0, horth 0 4 w0 (by omega) hw0,
            hkill (triB K) 0 w0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB, mul_zero,
              mul_one, add_zero]) hw0,
            hkill (triC K) 0 w0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC, mul_zero,
              mul_one, add_zero]) hw0,
            hkill (triD K) 0 w0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD, mul_zero,
              mul_one, add_zero]) hw0,
            hkill (triCB K) 0 w0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB, mul_zero,
              mul_one, add_zero]) hw0,
            smul_zero, add_zero]; abel
        have hact1 : x • w1 = algebraMap K (TriAlg K) x.e1 • w1 +
            algebraMap K (TriAlg K) x.b • (if cfg.sb then w2 else 0) +
            algebraMap K (TriAlg K) x.cb • (if cfg.sb && cfg.sc then w3 else 0) := by
          conv_lhs => rw [hdec x]
          simp only [add_smul, hsc, hw1, hwb, hwcb,
            horth 1 0 w1 (by omega) hw1, horth 1 2 w1 (by omega) hw1,
            horth 1 3 w1 (by omega) hw1, horth 1 4 w1 (by omega) hw1,
            hkill (triA K) 1 w1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA, mul_zero,
              mul_one, add_zero]) hw1,
            hkill (triC K) 1 w1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC, mul_zero,
              mul_one, add_zero]) hw1,
            hkill (triD K) 1 w1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD, mul_zero,
              mul_one, add_zero]) hw1,
            hkill (triE K) 1 w1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE, mul_zero,
              mul_one, add_zero]) hw1,
            smul_zero, add_zero, zero_add]; abel
        have hact2 : x • w2 = algebraMap K (TriAlg K) x.e2 • w2 +
            algebraMap K (TriAlg K) x.c • (if cfg.sc then w3 else 0) := by
          conv_lhs => rw [hdec x]
          simp only [add_smul, hsc, hw2, hwc,
            horth 2 0 w2 (by omega) hw2, horth 2 1 w2 (by omega) hw2,
            horth 2 3 w2 (by omega) hw2, horth 2 4 w2 (by omega) hw2,
            hkill (triA K) 2 w2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA, mul_zero,
              mul_one, add_zero]) hw2,
            hkill (triB K) 2 w2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB, mul_zero,
              mul_one, add_zero]) hw2,
            hkill (triD K) 2 w2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD, mul_zero,
              mul_one, add_zero]) hw2,
            hkill (triE K) 2 w2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE, mul_zero,
              mul_one, add_zero]) hw2,
            hkill (triCB K) 2 w2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB, mul_zero,
              mul_one, add_zero]) hw2,
            smul_zero, add_zero, zero_add]; abel
        have hact3 : x • w3 = algebraMap K (TriAlg K) x.e3 • w3 +
            algebraMap K (TriAlg K) x.d • (if cfg.sd then w4 else 0) := by
          conv_lhs => rw [hdec x]
          simp only [add_smul, hsc, hw3, hwd,
            horth 3 0 w3 (by omega) hw3, horth 3 1 w3 (by omega) hw3,
            horth 3 2 w3 (by omega) hw3, horth 3 4 w3 (by omega) hw3,
            hkill (triA K) 3 w3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA, mul_zero,
              mul_one, add_zero]) hw3,
            hkill (triB K) 3 w3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB, mul_zero,
              mul_one, add_zero]) hw3,
            hkill (triC K) 3 w3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC, mul_zero,
              mul_one, add_zero]) hw3,
            hkill (triE K) 3 w3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE, mul_zero,
              mul_one, add_zero]) hw3,
            hkill (triCB K) 3 w3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB, mul_zero,
              mul_one, add_zero]) hw3,
            smul_zero, add_zero, zero_add]; abel
        have hact4 : x • w4 = algebraMap K (TriAlg K) x.e4 • w4 := by
          conv_lhs => rw [hdec x]
          simp only [add_smul, hsc, hw4,
            horth 4 0 w4 (by omega) hw4, horth 4 1 w4 (by omega) hw4,
            horth 4 2 w4 (by omega) hw4, horth 4 3 w4 (by omega) hw4,
            hkill (triA K) 4 w4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA, mul_zero,
              mul_one, add_zero]) hw4,
            hkill (triB K) 4 w4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB, mul_zero,
              mul_one, add_zero]) hw4,
            hkill (triC K) 4 w4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC, mul_zero,
              mul_one, add_zero]) hw4,
            hkill (triD K) 4 w4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD, mul_zero,
              mul_one, add_zero]) hw4,
            hkill (triE K) 4 w4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE, mul_zero,
              mul_one, add_zero]) hw4,
            hkill (triCB K) 4 w4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB, mul_zero,
              mul_one, add_zero]) hw4,
            smul_zero, add_zero, zero_add]
        change algebraMap K (TriAlg K) (bmul cfg.s0 (x.e0 * m.v0)) • w0 +
          algebraMap K (TriAlg K) (bmul cfg.s1 (x.e1 * m.v1) + bmul cfg.sa (x.a * m.v0)) • w1 +
          algebraMap K (TriAlg K) (bmul cfg.s2 (x.e2 * m.v2) + bmul cfg.sb (x.b * m.v1)) • w2 +
          algebraMap K (TriAlg K) (bmul cfg.s3 (x.e3 * m.v3) + bmul cfg.sc (x.c * m.v2) +
            bmul (cfg.sb && cfg.sc) (x.cb * m.v1)) • w3 +
          algebraMap K (TriAlg K) (bmul cfg.s4 (x.e4 * m.v4) + bmul cfg.sd (x.d * m.v3) +
            bmul cfg.se (x.e * m.v0)) • w4 =
          x • (algebraMap K (TriAlg K) m.v0 • w0 + algebraMap K (TriAlg K) m.v1 • w1 +
            algebraMap K (TriAlg K) m.v2 • w2 + algebraMap K (TriAlg K) m.v3 • w3 +
              algebraMap K (TriAlg K) m.v4 • w4)
        rw [hbm_keep cfg.s0 x.e0 m.v0 m.h0, hbm_keep cfg.s1 x.e1 m.v1 m.h1,
          hbm_keep cfg.s2 x.e2 m.v2 m.h2, hbm_keep cfg.s3 x.e3 m.v3 m.h3,
          hbm_keep cfg.s4 x.e4 m.v4 m.h4]
        have mc : ∀ (p q : K) (z : M), algebraMap K (TriAlg K) p • (algebraMap K (TriAlg K) q • z) =
          algebraMap K (TriAlg K) (q * p) • z := fun p q z => by rw [← mul_smul, ← map_mul,
          mul_comm]
        simp only [smul_add, hcomm]
        simp only [hact0, hact1, hact2, hact3, hact4, map_add, add_smul, hbm_smul, smul_add, mc]
        abel }
  have hφK : ∀ (φ : KView K M →ₗ[K] K)
      (r : K) (y : M), φ ⟨algebraMap K (TriAlg K) r • y⟩ = r * φ ⟨y⟩ :=
    fun φ r y => by rw [kView_smul, φ.map_smul, smul_eq_mul]
  have hbm_φ : ∀ (b : Bool)
      (φ : KView K M →ₗ[K] K)
      (r : K) (y : M), (b = false → φ = 0) → r * φ ⟨y⟩ = bmul b (r * φ ⟨y⟩) := by
    intro b φ r y h; cases b
    · rw [h rfl]; change r * 0 = bmul false (r * 0); rw [mul_zero, bmul_zero]
    · rfl
  have hbm_mul : ∀ (b : Bool) (r s : K), r * bmul b s = bmul b (r * s) := by
    intro b r s; cases b <;> simp [bmul]
  let π : M →ₗ[TriAlg K] TriRep K cfg :=
    { toFun := fun y => ⟨φ0 ⟨y⟩, φ1 ⟨y⟩, φ2 ⟨y⟩, φ3 ⟨y⟩, φ4 ⟨y⟩,
        fun h => by rw [hφ0_s h]; rfl, fun h => by rw [hφ1_s h]; rfl, fun h => by rw [hφ2_s h]; rfl,
        fun h => by rw [hφ3_s h]; rfl, fun h => by rw [hφ4_s h]; rfl⟩
      map_add' := fun y₁ y₂ => by apply TriRep.ext <;> simp [kView_add, triRep_a0, triRep_a1,
        triRep_a2, triRep_a3, triRep_a4]
      map_smul' := fun x y => by
        have hne : ∀ i j : Fin 5, i ≠ j → triIdem K i * triIdem K j = 0 :=
          (triAlg_strictly_triangular K).2.2.2.1
        apply TriRep.ext
        · change φ0 ⟨x • y⟩ = bmul cfg.s0 (x.e0 * φ0 ⟨y⟩)
          conv_lhs => rw [hdec x]
          simp only [add_smul, kView_add, map_add, hsc, hφK, hφ0,
            hφ_orth φ0 0 (triIdem K 1) y hφ0 (hne 0 1 (by omega)),
            hφ_orth φ0 0 (triIdem K 2) y hφ0 (hne 0 2 (by omega)),
            hφ_orth φ0 0 (triIdem K 3) y hφ0 (hne 0 3 (by omega)),
            hφ_orth φ0 0 (triIdem K 4) y hφ0 (hne 0 4 (by omega)),
            hφ_orth φ0 0 (triA K) y hφ0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ0 0 (triB K) y hφ0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ0 0 (triC K) y hφ0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ0 0 (triD K) y hφ0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ0 0 (triE K) y hφ0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ0 0 (triCB K) y hφ0 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB,
              mul_zero, mul_one, add_zero]),
            mul_zero, add_zero]
          exact hbm_φ cfg.s0 φ0 x.e0 y hφ0_s
        · change φ1 ⟨x • y⟩ = bmul cfg.s1 (x.e1 * φ1 ⟨y⟩) + bmul cfg.sa (x.a * φ0 ⟨y⟩)
          conv_lhs => rw [hdec x]
          simp only [add_smul, kView_add, map_add, hsc, hφK, hφ1, hφa, hbm_mul,
            hφ_orth φ1 1 (triIdem K 0) y hφ1 (hne 1 0 (by omega)),
            hφ_orth φ1 1 (triIdem K 2) y hφ1 (hne 1 2 (by omega)),
            hφ_orth φ1 1 (triIdem K 3) y hφ1 (hne 1 3 (by omega)),
            hφ_orth φ1 1 (triIdem K 4) y hφ1 (hne 1 4 (by omega)),
            hφ_orth φ1 1 (triB K) y hφ1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ1 1 (triC K) y hφ1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ1 1 (triD K) y hφ1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ1 1 (triE K) y hφ1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ1 1 (triCB K) y hφ1 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB,
              mul_zero, mul_one, add_zero]),
            mul_zero, add_zero, zero_add]
          rw [← hbm_φ cfg.s1 φ1 x.e1 y hφ1_s]
        · change φ2 ⟨x • y⟩ = bmul cfg.s2 (x.e2 * φ2 ⟨y⟩) + bmul cfg.sb (x.b * φ1 ⟨y⟩)
          conv_lhs => rw [hdec x]
          simp only [add_smul, kView_add, map_add, hsc, hφK, hφ2, hφb, hbm_mul,
            hφ_orth φ2 2 (triIdem K 0) y hφ2 (hne 2 0 (by omega)),
            hφ_orth φ2 2 (triIdem K 1) y hφ2 (hne 2 1 (by omega)),
            hφ_orth φ2 2 (triIdem K 3) y hφ2 (hne 2 3 (by omega)),
            hφ_orth φ2 2 (triIdem K 4) y hφ2 (hne 2 4 (by omega)),
            hφ_orth φ2 2 (triA K) y hφ2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ2 2 (triC K) y hφ2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ2 2 (triD K) y hφ2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ2 2 (triE K) y hφ2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ2 2 (triCB K) y hφ2 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB,
              mul_zero, mul_one, add_zero]),
            mul_zero, add_zero, zero_add]
          rw [← hbm_φ cfg.s2 φ2 x.e2 y hφ2_s]
        · change φ3 ⟨x • y⟩ = bmul cfg.s3 (x.e3 * φ3 ⟨y⟩) + bmul cfg.sc (x.c * φ2 ⟨y⟩) +
            bmul (cfg.sb && cfg.sc) (x.cb * φ1 ⟨y⟩)
          conv_lhs => rw [hdec x]
          simp only [add_smul, kView_add, map_add, hsc, hφK, hφ3, hφc, hφcb, hbm_mul,
            hφ_orth φ3 3 (triIdem K 0) y hφ3 (hne 3 0 (by omega)),
            hφ_orth φ3 3 (triIdem K 1) y hφ3 (hne 3 1 (by omega)),
            hφ_orth φ3 3 (triIdem K 2) y hφ3 (hne 3 2 (by omega)),
            hφ_orth φ3 3 (triIdem K 4) y hφ3 (hne 3 4 (by omega)),
            hφ_orth φ3 3 (triA K) y hφ3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ3 3 (triB K) y hφ3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ3 3 (triD K) y hφ3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triD,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ3 3 (triE K) y hφ3 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triE,
              mul_zero, mul_one, add_zero]),
            mul_zero, add_zero, zero_add]
          rw [← hbm_φ cfg.s3 φ3 x.e3 y hφ3_s]
        · change φ4 ⟨x • y⟩ = bmul cfg.s4 (x.e4 * φ4 ⟨y⟩) + bmul cfg.sd (x.d * φ3 ⟨y⟩) +
            bmul cfg.se (x.e * φ0 ⟨y⟩)
          conv_lhs => rw [hdec x]
          simp only [add_smul, kView_add, map_add, hsc, hφK, hφ4, hφd, hφe, hbm_mul,
            hφ_orth φ4 4 (triIdem K 0) y hφ4 (hne 4 0 (by omega)),
            hφ_orth φ4 4 (triIdem K 1) y hφ4 (hne 4 1 (by omega)),
            hφ_orth φ4 4 (triIdem K 2) y hφ4 (hne 4 2 (by omega)),
            hφ_orth φ4 4 (triIdem K 3) y hφ4 (hne 4 3 (by omega)),
            hφ_orth φ4 4 (triA K) y hφ4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triA,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ4 4 (triB K) y hφ4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triB,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ4 4 (triC K) y hφ4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triC,
              mul_zero, mul_one, add_zero]),
            hφ_orth φ4 4 (triCB K) y hφ4 (by simp only [tri_mul_eq, tri_zero_eq, triIdem, triCB,
              mul_zero, mul_one, add_zero]),
            mul_zero, add_zero, zero_add]
          rw [← hbm_φ cfg.s4 φ4 x.e4 y hφ4_s] }
  refine iso_of_retract_of_indecomposable hM ι π fun m => ?_
  have hcross : ∀ (φ : KView K M →ₗ[K] K)
      (i j : Fin 5) (w : M), i ≠ j → (∀ z : M, φ ⟨triIdem K i • z⟩ = φ ⟨z⟩) →
      triIdem K j • w = w → φ ⟨w⟩ = 0 := fun φ i j w hij hφi hwj => by
    rw [← hwj]; exact hφ_orth φ i (triIdem K j) w hφi
      ((triAlg_strictly_triangular K).2.2.2.1 i j hij)
  have hdiag : ∀ (b : Bool) (v : K) (fw : K), (b = false → v = 0) → (b = true → fw = 1) →
      v * fw = v := by intro b v fw hv hfw; cases b <;> simp [hv, hfw]
  apply TriRep.ext
  · change φ0 ⟨ι m⟩ = m.v0
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, kView_add, map_add, hφK,
      hcross φ0 0 1 w1 (by omega) hφ0 hw1, hcross φ0 0 2 w2 (by omega) hφ0 hw2,
      hcross φ0 0 3 w3 (by omega) hφ0 hw3, hcross φ0 0 4 w4 (by omega) hφ0 hw4,
      mul_zero, add_zero, hdiag cfg.s0 m.v0 (φ0 ⟨w0⟩) m.h0 hd0]
  · change φ1 ⟨ι m⟩ = m.v1
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, kView_add, map_add, hφK,
      hcross φ1 1 0 w0 (by omega) hφ1 hw0, hcross φ1 1 2 w2 (by omega) hφ1 hw2,
      hcross φ1 1 3 w3 (by omega) hφ1 hw3, hcross φ1 1 4 w4 (by omega) hφ1 hw4,
      mul_zero, add_zero, zero_add, hdiag cfg.s1 m.v1 (φ1 ⟨w1⟩) m.h1 hd1]
  · change φ2 ⟨ι m⟩ = m.v2
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, kView_add, map_add, hφK,
      hcross φ2 2 0 w0 (by omega) hφ2 hw0, hcross φ2 2 1 w1 (by omega) hφ2 hw1,
      hcross φ2 2 3 w3 (by omega) hφ2 hw3, hcross φ2 2 4 w4 (by omega) hφ2 hw4,
      mul_zero, add_zero, zero_add, hdiag cfg.s2 m.v2 (φ2 ⟨w2⟩) m.h2 hd2]
  · change φ3 ⟨ι m⟩ = m.v3
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, kView_add, map_add, hφK,
      hcross φ3 3 0 w0 (by omega) hφ3 hw0, hcross φ3 3 1 w1 (by omega) hφ3 hw1,
      hcross φ3 3 2 w2 (by omega) hφ3 hw2, hcross φ3 3 4 w4 (by omega) hφ3 hw4,
      mul_zero, add_zero, zero_add, hdiag cfg.s3 m.v3 (φ3 ⟨w3⟩) m.h3 hd3]
  · change φ4 ⟨ι m⟩ = m.v4
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, kView_add, map_add, hφK,
      hcross φ4 4 0 w0 (by omega) hφ4 hw0, hcross φ4 4 1 w1 (by omega) hφ4 hw1,
      hcross φ4 4 2 w2 (by omega) hφ4 hw2, hcross φ4 4 3 w3 (by omega) hφ4 hw3,
      mul_zero, add_zero, zero_add, hdiag cfg.s4 m.v4 (φ4 ⟨w4⟩) m.h4 hd4]

/-- Multiplication by any `p : TriAlg K` is a `K`-linear endomorphism of `M`. -/
private def triLmul {K : Type u} [Field K] (M : ModuleCat.{u} (TriAlg K)) (p : TriAlg K) :
    KView K M →ₗ[K] KView K M where
  toFun x := ⟨p • x.val⟩
  map_add' x y := congrArg KView.mk (smul_add p x.val y.val)
  map_smul' r x := congrArg KView.mk (by
    change p • (algebraMap K (TriAlg K) r • x.val) = algebraMap K (TriAlg K) r • (p • x.val)
    rw [← mul_smul, ← Algebra.commutes, mul_smul])

/-- Dimension-free classification of ALL (even a priori infinite-dimensional) indecomposable
left `TriAlg K`-modules: peeling the decoupled `b, c`-chain (`P1, M12, P2, S2`) leaves the
Dynkin `A_4` zigzag `1 <-a- 0 -e-> 4 <-d- 3`, which splits into the remaining `10` string
modules (`M1043, M043, P3, S3, P0, M04, M01, S0, S1, S4`). -/
private lemma triAlg_classify_indecomposable (K : Type u) [Field K]
    (M : ModuleCat.{u} (TriAlg K)) (hM : Indecomposable M) :
    ∃ k : Fin 14, Nonempty (M ≅ triInd K k) := by
  let W := KView K M
  have hmul : ∀ (p q : TriAlg K) (x : M), p • (q • x) = (p * q) • x :=
    fun p q x => (mul_smul p q x).symm
  have hidem : ∀ (i : Fin 5) (x : M), triIdem K i • (triIdem K i • x) = triIdem K i • x :=
    fun i x => by rw [hmul, (triAlg_strictly_triangular K).2.2.1 i]
  have hz0 : ∀ i : Fin 5, triIdem K i • (0 : M) = 0 := fun i => smul_zero _
  -- Step 1: `cb ≠ 0` -> `P1` (k = 11)
  by_cases hcb : ∃ u : M, triCB K • u ≠ 0
  · obtain ⟨u₀, hu₀⟩ := hcb
    let w1 : M := triIdem K 1 • u₀
    let w2 : M := triB K • w1
    let w3 : M := triCB K • w1
    have hw3ne : w3 ≠ 0 := by
      change triCB K • (triIdem K 1 • u₀) ≠ 0
      rwa [hmul, show triCB K * triIdem K 1 = triCB K by simp only [tri_mul_eq, triIdem, triCB,
        mul_zero, mul_one, add_zero, zero_add]]
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hw3ne (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ3 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 3))
    let φ2 : W →ₗ[K] K := ψ.comp (triLmul M (triC K))
    let φ1 : W →ₗ[K] K := ψ.comp (triLmul M (triCB K))
    have hw3_id : triIdem K 3 • w3 = w3 := by
      change triIdem K 3 • (triCB K • w1) = triCB K • w1
      rw [hmul, show triIdem K 3 * triCB K = triCB K by simp only [tri_mul_eq, triIdem, triCB,
        mul_zero, mul_one, add_zero]]
    have hwc : triC K • w2 = w3 := by
      change triC K • (triB K • w1) = triCB K • w1
      rw [hmul, show triC K * triB K = triCB K by simp only [tri_mul_eq, triB, triC, triCB,
        mul_zero, mul_one, add_zero, zero_add]]
    exact ⟨11, tri_mk_retract hM 11 0 w1 w2 w3 0 (hz0 0) (hidem 1 u₀)
      (by change triIdem K 2 • (triB K • w1) = _; rw [hmul, show triIdem K 2 * triB K =
        triB K by simp only [tri_mul_eq, triIdem, triB, mul_zero, mul_one, add_zero]])
      hw3_id (hz0 4)
      (smul_zero _) rfl hwc
      (by change triD K • (triCB K • w1) = 0; rw [hmul, show triD K * triCB K =
        0 by simp only [tri_mul_eq, tri_zero_eq, triD, triCB, mul_zero, mul_one, add_zero],
        zero_smul])
      (smul_zero _) rfl
      0 φ1 φ2 φ3 0 (fun _ => rfl) (by simp [triCfg, cfgP1, mkCfg])
      (by simp [triCfg, cfgP1, mkCfg]) (by simp [triCfg, cfgP1, mkCfg]) (fun _ => rfl)
      (fun _ => rfl)
      (fun x => by change ψ ⟨triCB K • (triIdem K 1 • x)⟩ = ψ ⟨triCB K • x⟩; rw [hmul,
        show triCB K * triIdem K 1 = triCB K by simp only [tri_mul_eq, triIdem, triCB, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triC K • (triIdem K 2 • x)⟩ = ψ ⟨triC K • x⟩; rw [hmul,
        show triC K * triIdem K 2 = triC K by simp only [tri_mul_eq, triIdem, triC, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 3 • (triIdem K 3 • x)⟩ = ψ ⟨triIdem K 3 • x⟩; rw [hidem])
      (fun _ => rfl)
      (fun x => by
        change ψ ⟨triCB K • (triA K • x)⟩ = 0
        rw [hmul, show triCB K * triA K = 0 by
          simp only [tri_mul_eq, tri_zero_eq, triA, triCB, mul_zero, mul_one, add_zero],
          zero_smul, kView_zero, map_zero])
      (fun x => by change ψ ⟨triC K • (triB K • x)⟩ = ψ ⟨triCB K • x⟩; rw [hmul,
        show triC K * triB K = triCB K by simp only [tri_mul_eq, triB, triC, triCB, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 3 • (triC K • x)⟩ = ψ ⟨triC K • x⟩; rw [hmul,
        show triIdem K 3 * triC K = triC K by simp only [tri_mul_eq, triIdem, triC, mul_zero,
        mul_one, add_zero]])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 3 • (triCB K • x)⟩ = ψ ⟨triCB K • x⟩; rw [hmul,
        show triIdem K 3 * triCB K = triCB K by simp only [tri_mul_eq, triIdem, triCB, mul_zero,
        mul_one, add_zero]])
      (by simp [triCfg, cfgP1, mkCfg]) (fun _ => hψ)
      (fun _ => by change ψ ⟨triC K • w2⟩ = 1; rw [hwc]; exact hψ)
      (fun _ => by change ψ ⟨triIdem K 3 • w3⟩ = 1; rw [hw3_id]; exact hψ)
      (by simp [triCfg, cfgP1, mkCfg])⟩
  have hcb0 : ∀ x : M, triCB K • x = 0 := fun x => Classical.not_not.mp fun h => hcb ⟨x, h⟩
  -- Step 2: `cb = 0`, `b ≠ 0` -> `M12` (k = 6)
  by_cases hb : ∃ u : M, triB K • u ≠ 0
  · obtain ⟨u₀, hu₀⟩ := hb
    let w1 : M := triIdem K 1 • u₀
    let w2 : M := triB K • w1
    have hw2ne : w2 ≠ 0 := by
      change triB K • (triIdem K 1 • u₀) ≠ 0
      rwa [hmul, show triB K * triIdem K 1 = triB K by simp only [tri_mul_eq, triIdem, triB,
        mul_zero, mul_one, add_zero, zero_add]]
    have hw2_id : triIdem K 2 • w2 = w2 := by
      change triIdem K 2 • (triB K • w1) = _
      rw [hmul, show triIdem K 2 * triB K = triB K by simp only [tri_mul_eq, triIdem, triB,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hw2ne (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ2 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 2))
    let φ1 : W →ₗ[K] K := ψ.comp (triLmul M (triB K))
    exact ⟨6, tri_mk_retract hM 6 0 w1 w2 0 0 (hz0 0) (hidem 1 u₀) hw2_id (hz0 3) (hz0 4)
      (smul_zero _) rfl
      (by
        change triC K • (triB K • w1) = 0
        rw [hmul, show triC K * triB K = triCB K by
          simp only [tri_mul_eq, triB, triC, triCB, mul_zero, mul_one, add_zero, zero_add],
          hcb0])
      (smul_zero _) (smul_zero _) (hcb0 w1)
      0 φ1 φ2 0 0 (fun _ => rfl) (by simp [triCfg, cfgM12, mkCfg])
      (by simp [triCfg, cfgM12, mkCfg]) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
      (fun x => by change ψ ⟨triB K • (triIdem K 1 • x)⟩ = ψ ⟨triB K • x⟩; rw [hmul,
        show triB K * triIdem K 1 = triB K by simp only [tri_mul_eq, triIdem, triB, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 2 • (triIdem K 2 • x)⟩ = ψ ⟨triIdem K 2 • x⟩; rw [hidem])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by
        change ψ ⟨triB K • (triA K • x)⟩ = 0
        rw [hmul, show triB K * triA K = 0 by
          simp only [tri_mul_eq, tri_zero_eq, triA, triB, mul_zero, mul_one, add_zero],
          zero_smul, kView_zero, map_zero])
      (fun x => by change ψ ⟨triIdem K 2 • (triB K • x)⟩ = ψ ⟨triB K • x⟩; rw [hmul,
        show triIdem K 2 * triB K = triB K by simp only [tri_mul_eq, triIdem, triB, mul_zero,
        mul_one, add_zero]])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgM12, mkCfg]) (fun _ => hψ)
      (fun _ => by change ψ ⟨triIdem K 2 • w2⟩ = 1; rw [hw2_id]; exact hψ)
      (by simp [triCfg, cfgM12, mkCfg]) (by simp [triCfg, cfgM12, mkCfg])⟩
  have hb0 : ∀ x : M, triB K • x = 0 := fun x => Classical.not_not.mp fun h => hb ⟨x, h⟩
  -- Step 3: `b = 0`, `c ≠ 0` -> `P2` (k = 7)
  by_cases hc : ∃ u : M, triC K • u ≠ 0
  · obtain ⟨u₀, hu₀⟩ := hc
    let w2 : M := triIdem K 2 • u₀
    let w3 : M := triC K • w2
    have hw3ne : w3 ≠ 0 := by
      change triC K • (triIdem K 2 • u₀) ≠ 0
      rwa [hmul, show triC K * triIdem K 2 = triC K by simp only [tri_mul_eq, triIdem, triC,
        mul_zero, mul_one, add_zero, zero_add]]
    have hw3_id : triIdem K 3 • w3 = w3 := by
      change triIdem K 3 • (triC K • w2) = _
      rw [hmul, show triIdem K 3 * triC K = triC K by simp only [tri_mul_eq, triIdem, triC,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hw3ne (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ3 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 3))
    let φ2 : W →ₗ[K] K := ψ.comp (triLmul M (triC K))
    exact ⟨7, tri_mk_retract hM 7 0 0 w2 w3 0 (hz0 0) (hz0 1) (hidem 2 u₀) hw3_id (hz0 4)
      (smul_zero _) (smul_zero _) rfl
      (by change triD K • (triC K • w2) = 0; rw [hmul, show triD K * triC K =
        0 by simp only [tri_mul_eq, tri_zero_eq, triC, triD, mul_zero, mul_one, add_zero],
        zero_smul])
      (smul_zero _) (smul_zero _)
      0 0 φ2 φ3 0 (fun _ => rfl) (fun _ => rfl) (by simp [triCfg, cfgP2, mkCfg])
      (by simp [triCfg, cfgP2, mkCfg]) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triC K • (triIdem K 2 • x)⟩ = ψ ⟨triC K • x⟩; rw [hmul,
        show triC K * triIdem K 2 = triC K by simp only [tri_mul_eq, triIdem, triC, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 3 • (triIdem K 3 • x)⟩ = ψ ⟨triIdem K 3 • x⟩; rw [hidem])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triC K • (triB K • x)⟩ = 0; rw [hb0, smul_zero, kView_zero, map_zero])
      (fun x => by change ψ ⟨triIdem K 3 • (triC K • x)⟩ = ψ ⟨triC K • x⟩; rw [hmul,
        show triIdem K 3 * triC K = triC K by simp only [tri_mul_eq, triIdem, triC, mul_zero,
        mul_one, add_zero]])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 3 • (triCB K • x)⟩ = 0; rw [hcb0, smul_zero, kView_zero,
        map_zero])
      (by simp [triCfg, cfgP2, mkCfg]) (by simp [triCfg, cfgP2, mkCfg]) (fun _ => hψ)
      (fun _ => by change ψ ⟨triIdem K 3 • w3⟩ = 1; rw [hw3_id]; exact hψ)
      (by simp [triCfg, cfgP2, mkCfg])⟩
  have hc0 : ∀ x : M, triC K • x = 0 := fun x => Classical.not_not.mp fun h => hc ⟨x, h⟩
  -- Step 4: `b = c = 0`, `e2 ≠ 0` -> `S2` (k = 2)
  by_cases he2 : ∃ u : M, triIdem K 2 • u ≠ 0
  · obtain ⟨u₀, hu₀⟩ := he2
    let w2 : M := triIdem K 2 • u₀
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (w := ⟨w2⟩) (fun h =>
      hu₀ (congrArg (KView.val (K := K) (M := M)) h))
    let φ2 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 2))
    exact ⟨2, tri_mk_retract hM 2 0 0 w2 0 0 (hz0 0) (hz0 1) (hidem 2 u₀) (hz0 3) (hz0 4)
      (smul_zero _) (smul_zero _) (hc0 w2) (smul_zero _) (smul_zero _) (smul_zero _)
      0 0 φ2 0 0 (fun _ => rfl) (fun _ => rfl) (by simp [triCfg, cfgS2, mkCfg])
      (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 2 • (triB K • x)⟩ = 0; rw [hb0, smul_zero, kView_zero,
        map_zero])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgS2, mkCfg]) (by simp [triCfg, cfgS2, mkCfg])
      (fun _ => by change ψ ⟨triIdem K 2 • (triIdem K 2 • u₀)⟩ = 1; rw [hidem]; exact hψ)
      (by simp [triCfg, cfgS2, mkCfg]) (by simp [triCfg, cfgS2, mkCfg])⟩
  -- Now `b = c = cb = 0` and `e2 = 0`: pure Dynkin `A_4` zigzag `1 <-a- 0 -e-> 4 <-d- 3`.
  have he20 : ∀ x : M, triIdem K 2 • x = 0 := fun x => Classical.not_not.mp fun h => he2 ⟨x, h⟩
  let fA : W →ₗ[K] W := triLmul M (triA K)
  let fD : W →ₗ[K] W := triLmul M (triD K)
  let fE : W →ₗ[K] W := triLmul M (triE K)
  let E0 : Submodule K W := Submodule.map fE (LinearMap.ker fA)
  let imE : Submodule K W := LinearMap.range fE
  let imD : Submodule K W := LinearMap.range fD
  -- Step 5: `(imE ∩ imD)` not contained in `E0` -> `M1043` (k = 13)
  by_cases h1043 : ∃ u₀ : M, (⟨triE K • u₀⟩ : W) ∈ imD ∧ (⟨triE K • u₀⟩ : W) ∉ E0
  · obtain ⟨u₀, ⟨⟨u₃⟩, hu₃⟩, hnotE0⟩ := h1043
    let w0 : M := triIdem K 0 • u₀
    let w1 : M := triA K • w0
    let w3 : M := triIdem K 3 • u₃
    let w4 : M := triE K • w0
    have hw4_eq : w4 = triE K • u₀ := by
      change triE K • (triIdem K 0 • u₀) = _
      rw [hmul, show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero, zero_add]]
    have hwd : triD K • w3 = w4 := by
      change triD K • (triIdem K 3 • u₃) = w4
      rw [hmul, show triD K * triIdem K 3 = triD K by simp only [tri_mul_eq, triIdem, triD,
        mul_zero, mul_one, add_zero, zero_add], hw4_eq]
      exact congrArg (KView.val (K := K) (M := M)) hu₃
    have hw4_id : triIdem K 4 • w4 = w4 := by
      change triIdem K 4 • (triE K • w0) = _
      rw [hmul, show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero]]
    have hw4_not : (⟨w4⟩ : W) ∉ E0 := by rw [hw4_eq]; exact hnotE0
    obtain ⟨ψ, hψ1, hψ0⟩ := exists_dual_eq_one_vanishing E0 hw4_not
    let φ4 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 4))
    let φ0 : W →ₗ[K] K := ψ.comp fE
    let φ3 : W →ₗ[K] K := ψ.comp fD
    obtain ⟨π1, hπ1⟩ := exists_linear_factor fA φ0 fun x hx => hψ0 (fE x) ⟨x, hx, rfl⟩
    let φ1 : W →ₗ[K] K := π1.comp (triLmul M (triIdem K 1))
    have hφa : ∀ x : M, φ1 ⟨triA K • x⟩ = φ0 ⟨x⟩ := fun x => by
      change π1 ⟨triIdem K 1 • (triA K • x)⟩ = φ0 ⟨x⟩
      rw [hmul, show triIdem K 1 * triA K = triA K by simp only [tri_mul_eq, triIdem, triA,
        mul_zero, mul_one, add_zero]]
      exact hπ1 ⟨x⟩
    exact ⟨13, tri_mk_retract hM 13 w0 w1 0 w3 w4 (hidem 0 u₀)
      (by change triIdem K 1 • (triA K • w0) = _; rw [hmul, show triIdem K 1 * triA K =
        triA K by simp only [tri_mul_eq, triIdem, triA, mul_zero, mul_one, add_zero]])
      (hz0 2) (hidem 3 u₃) hw4_id
      rfl (hb0 w1) (smul_zero _) hwd rfl (hcb0 w1)
      φ0 φ1 0 φ3 φ4
      (by simp [triCfg, cfgM1043, mkCfg]) (by simp [triCfg, cfgM1043, mkCfg]) (fun _ => rfl)
      (by simp [triCfg, cfgM1043, mkCfg]) (by simp [triCfg, cfgM1043, mkCfg])
      (fun x => by change ψ ⟨triE K • (triIdem K 0 • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change π1 ⟨triIdem K 1 • (triIdem K 1 • x)⟩ = π1 ⟨triIdem K 1 • x⟩; rw [hidem])
      (fun _ => rfl)
      (fun x => by change ψ ⟨triD K • (triIdem K 3 • x)⟩ = ψ ⟨triD K • x⟩; rw [hmul,
        show triD K * triIdem K 3 = triD K by simp only [tri_mul_eq, triIdem, triD, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 4 • (triIdem K 4 • x)⟩ = ψ ⟨triIdem K 4 • x⟩; rw [hidem])
      (fun x => by simp only [triCfg, cfgM1043, mkCfg, bmul, ↓reduceIte]; exact hφa x) (fun _ =>
        rfl)
      (fun x => by change ψ ⟨triD K • (triC K • x)⟩ = 0; rw [hc0, smul_zero, kView_zero, map_zero])
      (fun x => by change ψ ⟨triIdem K 4 • (triD K • x)⟩ = ψ ⟨triD K • x⟩; rw [hmul,
        show triIdem K 4 * triD K = triD K by simp only [tri_mul_eq, triIdem, triD, mul_zero,
        mul_one, add_zero]])
      (fun x => by change ψ ⟨triIdem K 4 • (triE K • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero]])
      (fun x => by change ψ ⟨triD K • (triCB K • x)⟩ = 0; rw [hmul, show triD K * triCB K =
        0 by simp only [tri_mul_eq, tri_zero_eq, triD, triCB, mul_zero, zero_mul, add_zero],
        zero_smul, kView_zero, map_zero])
      (fun _ => hψ1) (fun _ => (hφa w0).trans hψ1) (by simp [triCfg, cfgM1043, mkCfg])
      (fun _ => by change ψ ⟨triD K • w3⟩ = 1; rw [hwd]; exact hψ1)
      (fun _ => by change ψ ⟨triIdem K 4 • w4⟩ = 1; rw [hw4_id]; exact hψ1)⟩
  -- Step 6: `E0 ∩ imD ≠ 0` -> `M043` (k = 12)
  by_cases h043 : ∃ y : M, (⟨y⟩ : W) ∈ E0 ∧ (⟨y⟩ : W) ∈ imD ∧ y ≠ 0
  · obtain ⟨y, ⟨⟨u₀⟩, hu₀A, hu₀E⟩, ⟨⟨u₃⟩, hu₃D⟩, hyne⟩ := h043
    let w0 : M := triIdem K 0 • u₀
    let w3 : M := triIdem K 3 • u₃
    have hwA : triA K • w0 = 0 := by
      change triA K • (triIdem K 0 • u₀) = 0
      rw [hmul, show triA K * triIdem K 0 = triA K by simp only [tri_mul_eq, triIdem, triA,
        mul_zero, mul_one, add_zero, zero_add]]; exact congrArg (KView.val (K := K) (M := M)) hu₀A
    have hwE : triE K • w0 = y := by
      change triE K • (triIdem K 0 • u₀) = y
      rw [hmul, show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero, zero_add]]; exact congrArg (KView.val (K := K) (M := M)) hu₀E
    have hwD : triD K • w3 = y := by
      change triD K • (triIdem K 3 • u₃) = y
      rw [hmul, show triD K * triIdem K 3 = triD K by simp only [tri_mul_eq, triIdem, triD,
        mul_zero, mul_one, add_zero, zero_add]]; exact congrArg (KView.val (K := K) (M := M)) hu₃D
    have hy_id : triIdem K 4 • y = y := by
      rw [← hwE, hmul, show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hyne (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ4 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 4))
    let φ0 : W →ₗ[K] K := ψ.comp fE
    let φ3 : W →ₗ[K] K := ψ.comp fD
    exact ⟨12, tri_mk_retract hM 12 w0 0 0 w3 y (hidem 0 u₀) (hz0 1) (hz0 2) (hidem 3 u₃) hy_id
      hwA (smul_zero _) (smul_zero _) hwD hwE (smul_zero _)
      φ0 0 0 φ3 φ4
      (by simp [triCfg, cfgM043, mkCfg]) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgM043, mkCfg]) (by simp [triCfg, cfgM043, mkCfg])
      (fun x => by change ψ ⟨triE K • (triIdem K 0 • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triD K • (triIdem K 3 • x)⟩ = ψ ⟨triD K • x⟩; rw [hmul,
        show triD K * triIdem K 3 = triD K by simp only [tri_mul_eq, triIdem, triD, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 4 • (triIdem K 4 • x)⟩ = ψ ⟨triIdem K 4 • x⟩; rw [hidem])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triD K • (triC K • x)⟩ = 0; rw [hc0, smul_zero, kView_zero, map_zero])
      (fun x => by change ψ ⟨triIdem K 4 • (triD K • x)⟩ = ψ ⟨triD K • x⟩; rw [hmul,
        show triIdem K 4 * triD K = triD K by simp only [tri_mul_eq, triIdem, triD, mul_zero,
        one_mul, add_zero]])
      (fun x => by change ψ ⟨triIdem K 4 • (triE K • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero]])
      (fun x => by change ψ ⟨triD K • (triCB K • x)⟩ = 0; rw [hmul, show triD K * triCB K =
        0 by simp only [tri_mul_eq, tri_zero_eq, triD, triCB, mul_zero, zero_mul, add_zero],
        zero_smul, kView_zero, map_zero])
      (fun _ => by change ψ ⟨triE K • w0⟩ = 1; rw [hwE]; exact hψ)
      (by simp [triCfg, cfgM043, mkCfg]) (by simp [triCfg, cfgM043, mkCfg])
      (fun _ => by change ψ ⟨triD K • w3⟩ = 1; rw [hwD]; exact hψ)
      (fun _ => by change ψ ⟨triIdem K 4 • y⟩ = 1; rw [hy_id]; exact hψ)⟩
  -- Now `imE ∩ imD = 0`!
  have hED_disj : ∀ u₃ : M, triD K • u₃ ≠ 0 → (⟨triD K • u₃⟩ : W) ∉ imE := by
    intro u₃ hne ⟨⟨u₀⟩, hu₀⟩
    have hmemD : (⟨triE K • u₀⟩ : W) ∈ imD := ⟨⟨u₃⟩, hu₀.symm⟩
    have hmemE0 : (⟨triE K • u₀⟩ : W) ∈ E0 :=
      Classical.not_not.mp fun hn => h1043 ⟨u₀, hmemD, hn⟩
    refine h043 ⟨triE K • u₀, hmemE0, hmemD, fun h => hne ?_⟩
    exact (congrArg (KView.val (K := K) (M := M)) hu₀).symm.trans h
  -- Step 7: `d ≠ 0` -> `P3` (k = 8)
  by_cases hd : ∃ u₃ : M, triD K • u₃ ≠ 0
  · obtain ⟨u₃, hu₃⟩ := hd
    let w3 : M := triIdem K 3 • u₃
    let w4 : M := triD K • w3
    have hw4_eq : w4 = triD K • u₃ := by
      change triD K • (triIdem K 3 • u₃) = _
      rw [hmul, show triD K * triIdem K 3 = triD K by simp only [tri_mul_eq, triIdem, triD,
        mul_zero, mul_one, add_zero, zero_add]]
    have hw4_id : triIdem K 4 • w4 = w4 := by
      change triIdem K 4 • (triD K • w3) = _
      rw [hmul, show triIdem K 4 * triD K = triD K by simp only [tri_mul_eq, triIdem, triD,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ1, hψ0⟩ := exists_dual_eq_one_vanishing imE (y := ⟨w4⟩)
      (by rw [hw4_eq]; exact hED_disj u₃ hu₃)
    let φ4 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 4))
    let φ3 : W →ₗ[K] K := ψ.comp fD
    exact ⟨8, tri_mk_retract hM 8 0 0 0 w3 w4 (hz0 0) (hz0 1) (hz0 2) (hidem 3 u₃) hw4_id
      (smul_zero _) (smul_zero _) (smul_zero _) rfl (smul_zero _) (smul_zero _)
      0 0 0 φ3 φ4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgP3, mkCfg]) (by simp [triCfg, cfgP3, mkCfg])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triD K • (triIdem K 3 • x)⟩ = ψ ⟨triD K • x⟩; rw [hmul,
        show triD K * triIdem K 3 = triD K by simp only [tri_mul_eq, triIdem, triD, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change ψ ⟨triIdem K 4 • (triIdem K 4 • x)⟩ = ψ ⟨triIdem K 4 • x⟩; rw [hidem])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triD K • (triC K • x)⟩ = 0; rw [hc0, smul_zero, kView_zero, map_zero])
      (fun x => by change ψ ⟨triIdem K 4 • (triD K • x)⟩ = ψ ⟨triD K • x⟩; rw [hmul,
        show triIdem K 4 * triD K = triD K by simp only [tri_mul_eq, triIdem, triD, mul_zero,
        mul_one, add_zero]])
      (fun x => by
        change ψ ⟨triIdem K 4 • (triE K • x)⟩ = 0
        rw [hmul, show triIdem K 4 * triE K = triE K by
          simp only [tri_mul_eq, triIdem, triE, mul_zero, mul_one, add_zero]]
        exact hψ0 _ ⟨⟨x⟩, rfl⟩)
      (fun x => by change ψ ⟨triD K • (triCB K • x)⟩ = 0; rw [hcb0, smul_zero, kView_zero,
        map_zero])
      (by simp [triCfg, cfgP3, mkCfg]) (by simp [triCfg, cfgP3, mkCfg])
      (by simp [triCfg, cfgP3, mkCfg]) (fun _ => hψ1)
      (fun _ => by change ψ ⟨triIdem K 4 • w4⟩ = 1; rw [hw4_id]; exact hψ1)⟩
  have hd0 : ∀ x : M, triD K • x = 0 := fun x => Classical.not_not.mp fun h => hd ⟨x, h⟩
  -- Step 8: `d = 0`, `e3 ≠ 0` -> `S3` (k = 3)
  by_cases he3 : ∃ u₃ : M, triIdem K 3 • u₃ ≠ 0
  · obtain ⟨u₃, hu₃⟩ := he3
    let w3 : M := triIdem K 3 • u₃
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (w := ⟨w3⟩) (fun h =>
      hu₃ (congrArg (KView.val (K := K) (M := M)) h))
    let φ3 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 3))
    exact ⟨3, tri_mk_retract hM 3 0 0 0 w3 0 (hz0 0) (hz0 1) (hz0 2) (hidem 3 u₃) (hz0 4)
      (smul_zero _) (smul_zero _) (smul_zero _) (hd0 w3) (smul_zero _) (smul_zero _)
      0 0 0 φ3 0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgS3, mkCfg]) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x)) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 3 • (triC K • x)⟩ = 0; rw [hc0, smul_zero, kView_zero,
        map_zero])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 3 • (triCB K • x)⟩ = 0; rw [hcb0, smul_zero, kView_zero,
        map_zero])
      (by simp [triCfg, cfgS3, mkCfg]) (by simp [triCfg, cfgS3, mkCfg])
      (by simp [triCfg, cfgS3, mkCfg])
      (fun _ => by change ψ ⟨triIdem K 3 • (triIdem K 3 • u₃)⟩ = 1; rw [hidem]; exact hψ)
      (by simp [triCfg, cfgS3, mkCfg])⟩
  have he30 : ∀ x : M, triIdem K 3 • x = 0 := fun x => Classical.not_not.mp fun h => he3 ⟨x, h⟩
  -- Step 9: `imE` not contained in `E0` -> `P0` (k = 10)
  by_cases hp0 : ∃ u₀ : M, (⟨triE K • u₀⟩ : W) ∉ E0
  · obtain ⟨u₀, hnotE0⟩ := hp0
    let w0 : M := triIdem K 0 • u₀
    let w1 : M := triA K • w0
    let w4 : M := triE K • w0
    have hw4_eq : w4 = triE K • u₀ := by
      change triE K • (triIdem K 0 • u₀) = _
      rw [hmul, show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero, zero_add]]
    have hw4_id : triIdem K 4 • w4 = w4 := by
      change triIdem K 4 • (triE K • w0) = _
      rw [hmul, show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ1, hψ0⟩ := exists_dual_eq_one_vanishing E0 (y := ⟨w4⟩)
      (by rw [hw4_eq]; exact hnotE0)
    let φ4 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 4))
    let φ0 : W →ₗ[K] K := ψ.comp fE
    obtain ⟨π1, hπ1⟩ := exists_linear_factor fA φ0 fun x hx => hψ0 (fE x) ⟨x, hx, rfl⟩
    let φ1 : W →ₗ[K] K := π1.comp (triLmul M (triIdem K 1))
    have hφa : ∀ x : M, φ1 ⟨triA K • x⟩ = φ0 ⟨x⟩ := fun x => by
      change π1 ⟨triIdem K 1 • (triA K • x)⟩ = φ0 ⟨x⟩
      rw [hmul, show triIdem K 1 * triA K = triA K by simp only [tri_mul_eq, triIdem, triA,
        mul_zero, mul_one, add_zero]]; exact hπ1 ⟨x⟩
    exact ⟨10, tri_mk_retract hM 10 w0 w1 0 0 w4 (hidem 0 u₀)
      (by change triIdem K 1 • (triA K • w0) = _; rw [hmul, show triIdem K 1 * triA K =
        triA K by simp only [tri_mul_eq, triIdem, triA, mul_zero, mul_one, add_zero]])
      (hz0 2) (hz0 3) hw4_id
      rfl (hb0 w1) (smul_zero _) (smul_zero _) rfl (hcb0 w1)
      φ0 φ1 0 0 φ4
      (by simp [triCfg, cfgP0, mkCfg]) (by simp [triCfg, cfgP0, mkCfg])
      (fun _ => rfl) (fun _ => rfl) (by simp [triCfg, cfgP0, mkCfg])
      (fun x => by change ψ ⟨triE K • (triIdem K 0 • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => by change π1 ⟨triIdem K 1 • (triIdem K 1 • x)⟩ = π1 ⟨triIdem K 1 • x⟩; rw [hidem])
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 4 • (triIdem K 4 • x)⟩ = ψ ⟨triIdem K 4 • x⟩; rw [hidem])
      (fun x => by simp only [triCfg, cfgP0, mkCfg, bmul, ↓reduceIte]; exact hφa x) (fun _ =>
        rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 4 • (triD K • x)⟩ = 0; rw [hd0, smul_zero, kView_zero,
        map_zero])
      (fun x => by change ψ ⟨triIdem K 4 • (triE K • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero]])
      (fun _ => rfl)
      (fun _ => hψ1) (fun _ => (hφa w0).trans hψ1) (by simp [triCfg, cfgP0, mkCfg])
      (by simp [triCfg, cfgP0, mkCfg])
      (fun _ => by change ψ ⟨triIdem K 4 • w4⟩ = 1; rw [hw4_id]; exact hψ1)⟩
  -- Step 10: `E0 ≠ 0` -> `M04` (k = 9)
  by_cases h04 : ∃ y : M, (⟨y⟩ : W) ∈ E0 ∧ y ≠ 0
  · obtain ⟨y, ⟨⟨u₀⟩, hu₀A, hu₀E⟩, hyne⟩ := h04
    let w0 : M := triIdem K 0 • u₀
    have hwA : triA K • w0 = 0 := by
      change triA K • (triIdem K 0 • u₀) = 0
      rw [hmul, show triA K * triIdem K 0 = triA K by simp only [tri_mul_eq, triIdem, triA,
        mul_zero, mul_one, add_zero, zero_add]]; exact congrArg (KView.val (K := K) (M := M)) hu₀A
    have hwE : triE K • w0 = y := by
      change triE K • (triIdem K 0 • u₀) = y
      rw [hmul, show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero, zero_add]]; exact congrArg (KView.val (K := K) (M := M)) hu₀E
    have hy_id : triIdem K 4 • y = y := by
      rw [← hwE, hmul, show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hyne (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ4 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 4))
    let φ0 : W →ₗ[K] K := ψ.comp fE
    exact ⟨9, tri_mk_retract hM 9 w0 0 0 0 y (hidem 0 u₀) (hz0 1) (hz0 2) (hz0 3) hy_id
      hwA (smul_zero _) (smul_zero _) (smul_zero _) hwE (smul_zero _)
      φ0 0 0 0 φ4
      (by simp [triCfg, cfgM04, mkCfg]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgM04, mkCfg])
      (fun x => by change ψ ⟨triE K • (triIdem K 0 • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triE K * triIdem K 0 = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 4 • (triD K • x)⟩ = 0; rw [hd0, smul_zero, kView_zero,
        map_zero])
      (fun x => by change ψ ⟨triIdem K 4 • (triE K • x)⟩ = ψ ⟨triE K • x⟩; rw [hmul,
        show triIdem K 4 * triE K = triE K by simp only [tri_mul_eq, triIdem, triE, mul_zero,
        one_mul, add_zero]])
      (fun _ => rfl)
      (fun _ => by change ψ ⟨triE K • w0⟩ = 1; rw [hwE]; exact hψ)
      (by simp [triCfg, cfgM04, mkCfg]) (by simp [triCfg, cfgM04, mkCfg])
      (by simp [triCfg, cfgM04, mkCfg])
      (fun _ => by change ψ ⟨triIdem K 4 • y⟩ = 1; rw [hy_id]; exact hψ)⟩
  have he0 : ∀ x : M, triE K • x = 0 := fun x => Classical.not_not.mp fun hne =>
    h04 ⟨triE K • x, Classical.not_not.mp (fun hn => hp0 ⟨x, hn⟩), hne⟩
  -- Step 11: `e = 0`, `a ≠ 0` -> `M01` (k = 5)
  by_cases ha : ∃ u₀ : M, triA K • u₀ ≠ 0
  · obtain ⟨u₀, hu₀⟩ := ha
    let w0 : M := triIdem K 0 • u₀
    let w1 : M := triA K • w0
    have hw1ne : w1 ≠ 0 := by
      change triA K • (triIdem K 0 • u₀) ≠ 0
      rwa [hmul, show triA K * triIdem K 0 = triA K by simp only [tri_mul_eq, triIdem, triA,
        mul_zero, mul_one, add_zero, zero_add]]
    have hw1_id : triIdem K 1 • w1 = w1 := by
      change triIdem K 1 • (triA K • w0) = _
      rw [hmul, show triIdem K 1 * triA K = triA K by simp only [tri_mul_eq, triIdem, triA,
        mul_zero, mul_one, add_zero]]
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hw1ne (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ1 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 1))
    let φ0 : W →ₗ[K] K := ψ.comp fA
    exact ⟨5, tri_mk_retract hM 5 w0 w1 0 0 0 (hidem 0 u₀) hw1_id (hz0 2) (hz0 3) (hz0 4)
      rfl (hb0 w1) (smul_zero _) (smul_zero _) (he0 w0) (hcb0 w1)
      φ0 φ1 0 0 0
      (by simp [triCfg, cfgM01, mkCfg]) (by simp [triCfg, cfgM01, mkCfg])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triA K • (triIdem K 0 • x)⟩ = ψ ⟨triA K • x⟩; rw [hmul,
        show triA K * triIdem K 0 = triA K by simp only [tri_mul_eq, triIdem, triA, mul_zero,
        mul_one, add_zero, zero_add]])
      (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 1 • (triA K • x)⟩ = ψ ⟨triA K • x⟩; rw [hmul,
        show triIdem K 1 * triA K = triA K by simp only [tri_mul_eq, triIdem, triA, mul_zero,
        mul_one, add_zero]])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => hψ) (fun _ => by change ψ ⟨triIdem K 1 • w1⟩ = 1; rw [hw1_id]; exact hψ)
      (by simp [triCfg, cfgM01, mkCfg]) (by simp [triCfg, cfgM01, mkCfg])
      (by simp [triCfg, cfgM01, mkCfg])⟩
  have ha0 : ∀ x : M, triA K • x = 0 := fun x => Classical.not_not.mp fun h => ha ⟨x, h⟩
  -- Step 12: all arrows act as `0` -> one of `S0` (0), `S1` (1), `S4` (4).
  by_cases hs0 : ∃ u : M, triIdem K 0 • u ≠ 0
  · obtain ⟨u, hu⟩ := hs0
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hu (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ0 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 0))
    exact ⟨0, tri_mk_retract hM 0 (triIdem K 0 • u) 0 0 0 0
      (hidem 0 u) (hz0 1) (hz0 2) (hz0 3) (hz0 4)
      (ha0 _) (smul_zero _) (smul_zero _) (smul_zero _) (he0 _) (smul_zero _)
      φ0 0 0 0 0 (by simp [triCfg, cfgS0, mkCfg]) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => by change ψ ⟨triIdem K _ • (triIdem K _ • u)⟩ = 1; rw [hidem]; exact hψ)
      (by simp [triCfg, cfgS0, mkCfg]) (by simp [triCfg, cfgS0, mkCfg])
      (by simp [triCfg, cfgS0, mkCfg]) (by simp [triCfg, cfgS0, mkCfg])⟩
  by_cases hs1 : ∃ u : M, triIdem K 1 • u ≠ 0
  · obtain ⟨u, hu⟩ := hs1
    obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hu (congrArg (KView.val
      (K := K) (M := M)) h))
    let φ1 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 1))
    exact ⟨1, tri_mk_retract hM 1 0 (triIdem K 1 • u) 0 0 0
      (hz0 0) (hidem 1 u) (hz0 2) (hz0 3) (hz0 4)
      (smul_zero _) (hb0 _) (smul_zero _) (smul_zero _) (smul_zero _) (hcb0 _)
      0 φ1 0 0 0 (fun _ => rfl) (by simp [triCfg, cfgS1, mkCfg]) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by change ψ ⟨triIdem K 1 • (triA K • x)⟩ = 0; rw [ha0, smul_zero, kView_zero,
        map_zero])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (by simp [triCfg, cfgS1, mkCfg])
      (fun _ => by change ψ ⟨triIdem K _ • (triIdem K _ • u)⟩ = 1; rw [hidem]; exact hψ)
      (by simp [triCfg, cfgS1, mkCfg]) (by simp [triCfg, cfgS1, mkCfg])
      (by simp [triCfg, cfgS1, mkCfg])⟩
  have hs4 : ∃ u : M, triIdem K 4 • u ≠ 0 := by
    by_contra hall
    apply hM.1
    rw [IsZero.iff_id_eq_zero]
    ext x
    change x = 0
    rw [← one_smul (TriAlg K) x, ← (triAlg_strictly_triangular K).1, Fin.sum_univ_five]
    simp only [add_smul,
      Classical.not_not.mp fun h => hs0 ⟨x, h⟩,
      Classical.not_not.mp fun h => hs1 ⟨x, h⟩,
      he20 x, he30 x,
      Classical.not_not.mp fun h => hall ⟨x, h⟩, add_zero]
  obtain ⟨u, hu⟩ := hs4
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (K := K) (V := W) (fun h => hu (congrArg (KView.val
    (K := K) (M := M)) h))
  let φ4 : W →ₗ[K] K := ψ.comp (triLmul M (triIdem K 4))
  exact ⟨4, tri_mk_retract hM 4 0 0 0 0 (triIdem K 4 • u)
    (hz0 0) (hz0 1) (hz0 2) (hz0 3) (hidem 4 u)
    (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
    0 0 0 0 φ4 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by simp [triCfg, cfgS4, mkCfg])
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => congrArg (fun z : M => ψ ⟨z⟩) (hidem _ x))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by change ψ ⟨triIdem K 4 • (triD K • x)⟩ = 0; rw [hd0, smul_zero, kView_zero,
      map_zero])
    (fun x => by change ψ ⟨triIdem K 4 • (triE K • x)⟩ = 0; rw [he0, smul_zero, kView_zero,
      map_zero])
    (fun _ => rfl)
    (by simp [triCfg, cfgS4, mkCfg]) (by simp [triCfg, cfgS4, mkCfg])
    (by simp [triCfg, cfgS4, mkCfg]) (by simp [triCfg, cfgS4, mkCfg])
    (fun _ => by change ψ ⟨triIdem K _ • (triIdem K _ • u)⟩ = 1; rw [hidem]; exact hψ)⟩

/-- Short `2`-cycle of nonzero non-isomorphisms `M1043 -> P1 -> M1043` in `ind(TriAlg K)`:
`f : M1043 ->> S3 >-> P1` and `g : P1 ->> S1 >-> M1043`. -/
private lemma triAlg_short_cycle (K : Type u) [Field K] :
    (∃ f : triInd K 13 ⟶ triInd K 11, f ≠ 0 ∧ ¬ IsIso f) ∧
    (∃ g : triInd K 11 ⟶ triInd K 13, g ≠ 0 ∧ ¬ IsIso g) := by
  let f : TriRep K cfgM1043 →ₗ[TriAlg K] TriRep K cfgP1 :=
    { toFun := fun m => ⟨0, 0, 0, m.v3, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        by simp [cfgP1, mkCfg], fun _ => rfl⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero]
      map_smul' := fun _ _ => by
        apply TriRep.ext <;> (
          simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
          simp [bmul, cfgM1043, cfgP1, mkCfg]) }
  let g : TriRep K cfgP1 →ₗ[TriAlg K] TriRep K cfgM1043 :=
    { toFun := fun m => ⟨0, m.v1, 0, 0, 0, fun _ => rfl, by simp [cfgM1043, mkCfg],
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      map_add' := fun _ _ => by apply TriRep.ext <;> simp only [triRep_a0, triRep_a1, triRep_a2,
        triRep_a3, triRep_a4, add_zero]
      map_smul' := fun _ _ => by
        apply TriRep.ext <;> (
          simp only [RingHom.id_apply, triRep_s0, triRep_s1, triRep_s2, triRep_s3, triRep_s4]
          simp [bmul, cfgP1, cfgM1043, mkCfg]) }
  refine ⟨⟨ModuleCat.ofHom f, fun h => ?_, ?_⟩, ⟨ModuleCat.ofHom g, fun h => ?_, ?_⟩⟩
  · have h1 := congrArg (fun q : triInd K 13 ⟶ triInd K 11 => q (triVec K cfgM1043 3)) h
    exact one_ne_zero (congrArg (fun z => z.v3) h1)
  · exact not_isIso_of_ker_ne_zero (ModuleCat.ofHom f) (x := triVec K cfgM1043 0)
      (fun h => one_ne_zero (α := K) (by
        simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
          cfgP1, cfgM1043, mkCfg] using congrArg (fun z => z.v0) h)) (by apply TriRep.ext <;> rfl)
  · have h1 := congrArg (fun q : triInd K 11 ⟶ triInd K 13 => q (triVec K cfgP1 1)) h
    exact one_ne_zero (congrArg TriRep.v1 h1)
  · exact not_isIso_of_ker_ne_zero (ModuleCat.ofHom g) (x := triVec K cfgP1 2)
      (fun h => one_ne_zero (α := K) (by
        simpa [triRep_z0, triRep_z1, triRep_z2, triRep_z3, triRep_z4, triVec, bmul,
          cfgP1, cfgM1043, mkCfg] using congrArg (fun z => z.v2) h)) (by apply TriRep.ext <;> rfl)

/-- The two-element field lifted to `Type u`, providing a concrete field in every universe `u`
without extra imports. -/
private def f2Add (a b : ULift.{u} Bool) : ULift.{u} Bool := ⟨xor a.down b.down⟩
private def f2Mul (a b : ULift.{u} Bool) : ULift.{u} Bool := ⟨a.down && b.down⟩

private instance f2CommRing : CommRing (ULift.{u} Bool) where
  zero := (⟨false⟩ : ULift.{u} Bool)
  one := (⟨true⟩ : ULift.{u} Bool)
  add := f2Add
  neg a := a
  sub := f2Add
  mul := f2Mul
  nsmul n a := if n % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else a
  zsmul n a := if n % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else a
  natCast n := if n % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool)
  intCast n := if n % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool)
  add_assoc a b c :=
    congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      rcases c with ⟨_ | _⟩ <;> rfl)
  zero_add a := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rfl)
  add_zero a := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rfl)
  add_comm a b := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl)
  neg_add_cancel a := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rfl)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    change (if (n + 1) % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else a) =
      f2Add (if n % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else a) a
    rcases a with ⟨_ | _⟩ <;>
      (by_cases h : n % 2 = 0
       · have h1 : (n + 1) % 2 ≠ 0 := by omega
         simp [h, h1, f2Add]
       · have h1 : (n + 1) % 2 = 0 := by omega
         simp [h, h1, f2Add])
  zsmul_zero' _ := rfl
  zsmul_succ' n a := by
    change (if (((n : ℤ) + 1) % 2 = 0) then (⟨false⟩ : ULift.{u} Bool) else a) =
      f2Add (if ((n : ℤ) % 2 = 0) then (⟨false⟩ : ULift.{u} Bool) else a) a
    rcases a with ⟨_ | _⟩ <;>
      (by_cases h : (n : ℤ) % 2 = 0
       · have h1 : ((n : ℤ) + 1) % 2 ≠ 0 := by omega
         simp [h, h1, f2Add]
       · have h1 : ((n : ℤ) + 1) % 2 = 0 := by omega
         simp [h, h1, f2Add])
  zsmul_neg' n a := by
    change (if (Int.negSucc n % 2 = 0) then (⟨false⟩ : ULift.{u} Bool) else a) =
      (if (((n : ℤ) + 1) % 2 = 0) then (⟨false⟩ : ULift.{u} Bool) else a)
    have hiff : (Int.negSucc n % 2 = 0) ↔ (((n : ℤ) + 1) % 2 = 0) := by omega
    by_cases h : ((n : ℤ) + 1) % 2 = 0 <;> simp [h, hiff.mpr, show _ from hiff]
  natCast_zero := rfl
  natCast_succ n := by
    change (if (n + 1) % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool)) =
      f2Add (if n % 2 =
        0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool)) (⟨true⟩ : ULift.{u} Bool)
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, f2Add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, f2Add]
  intCast_ofNat n := by
    change (if (n : ℤ) % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool)) =
      (if n % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool))
    by_cases h : n % 2 = 0
    · have h1 : (n : ℤ) % 2 = 0 := by omega
      simp [h, h1]
    · have h1 : (n : ℤ) % 2 ≠ 0 := by omega
      simp [h, h1]
  intCast_negSucc n := by
    change (if Int.negSucc n % 2 =
      0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool)) =
      (if (n + 1) % 2 = 0 then (⟨false⟩ : ULift.{u} Bool) else (⟨true⟩ : ULift.{u} Bool))
    by_cases h : (n + 1) % 2 = 0
    · have h1 : Int.negSucc n % 2 = 0 := by omega
      simp [h, h1]
    · have h1 : Int.negSucc n % 2 ≠ 0 := by omega
      simp [h, h1]
  mul_assoc a b c :=
    congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      rcases c with ⟨_ | _⟩ <;> rfl)
  one_mul a := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rfl)
  mul_one a := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rfl)
  mul_comm a b := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl)
  left_distrib a b c :=
    congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      rcases c with ⟨_ | _⟩ <;> rfl)
  right_distrib a b c :=
    congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
      rcases c with ⟨_ | _⟩ <;> rfl)
  zero_mul _ := rfl
  mul_zero a := congr_arg ULift.up (by rcases a with ⟨_ | _⟩ <;> rfl)

private instance f2Field : Field (ULift.{u} Bool) :=
  { f2CommRing with
    inv := fun a => a
    exists_pair_ne := ⟨(⟨false⟩ : ULift.{u} Bool), (⟨true⟩ : ULift.{u} Bool), fun h =>
      Bool.false_ne_true (congr_arg ULift.down h)⟩
    mul_inv_cancel := fun a ha => by
      rcases a with ⟨_ | _⟩
      · exact False.elim (ha rfl)
      · rfl
    inv_zero := rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-! ## Section 4. Main exported theorems -/

@[expose] public section

namespace Mathoverflow335609

/-- A left `A`-module is finite-dimensional over `K` and indecomposable. -/
def FiniteIndecomposable (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : Prop :=
  Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj M) ∧ Indecomposable M

/-- Existence of a nonempty cycle of nonzero non-isomorphisms among finite-dimensional
indecomposable left `A`-modules (failure of representation-directedness). -/
def HasIndecomposableCycle (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ M : Fin (n + 1) → ModuleCat.{u} A,
      (∀ i, FiniteIndecomposable K (M i)) ∧
      Nonempty (M 0 ≅ M (Fin.last n)) ∧
      ∀ i : Fin n, ∃ f : M i.castSucc ⟶ M i.succ, f ≠ 0 ∧ ¬ IsIso f

/-- Existence of a short cycle `M -> N -> M` of length `2` of nonzero non-isomorphisms
between finite-dimensional indecomposable left `A`-modules. -/
def HasShortIndecomposableCycle (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ M N : ModuleCat.{u} A,
    FiniteIndecomposable K M ∧
    FiniteIndecomposable K N ∧
    (∃ f : M ⟶ N, f ≠ 0 ∧ ¬ IsIso f) ∧
    (∃ g : N ⟶ M, g ≠ 0 ∧ ¬ IsIso g)

/-- A `K`-algebra `A` is representation-finite with exact indecomposable count `d` if there are
exactly `d` pairwise non-isomorphic finite-dimensional indecomposable left `A`-modules up to
isomorphism. -/
def HasExactIndecomposableCount (K A : Type u) [Field K] [Ring A] [Algebra K A] (d : ℕ) : Prop :=
  ∃ I : Fin d → ModuleCat.{u} A,
    (∀ k, FiniteIndecomposable K (I k)) ∧
    (∀ k l, Nonempty (I k ≅ I l) → k = l) ∧
    ∀ M : ModuleCat.{u} A, FiniteIndecomposable K M → ∃ k, Nonempty (M ≅ I k)

/-- A `K`-algebra `A` is representation-finite if it has only finitely many isomorphism classes
of finite-dimensional indecomposable left `A`-modules. -/
def IsRepresentationFinite (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ d : ℕ, HasExactIndecomposableCount K A d

/-- A ring is connected (indecomposable as a ring) if it is nontrivial and has no central
idempotents other than `0` and `1`. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, (∀ x : A, e * x = x * e) → e * e = e → e = 0 ∨ e = 1

/-- A `K`-algebra is strictly triangular on `n` vertices if it admits a complete orthogonal
family of `n` nonzero idempotents `e_0, ..., e_{n-1}` with `e_i A e_i = K e_i` and
`e_j A e_i = 0` for all `j < i` (so its Gabriel quiver is finite and acyclic). -/
def IsStrictlyTriangular (K A : Type u) [Field K] [Ring A] [Algebra K A] (n : ℕ) : Prop :=
  ∃ e : Fin n → A,
    (∑ i : Fin n, e i) = 1 ∧
    (∀ i, e i ≠ 0) ∧
    (∀ i, e i * e i = e i) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ (i : Fin n) (x : A), ∃ c : K, e i * x * e i = algebraMap K A c * e i) ∧
    (∀ i j : Fin n, j < i → ∀ x : A, e j * x * e i = 0)

/-- Strong exceptionality of all (not a priori finite-dimensional) indecomposable left
`A`-modules, together with projective dimension at most `2`. -/
def AllIndecomposablesExceptional (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∀ M : ModuleCat.{u} A, Indecomposable M →
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj M) ∧
    (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) ∧
    (∀ (Y : ModuleCat.{u} A) (i : ℕ), 2 < i → Subsingleton (Abelian.Ext M Y i))

/-- Infinite cyclic Nakayama family of counterexamples (Kupisch series `[2, 3, ..., 2, 3]`):
for every field `K : Type u` and every `m >= 2`, there exists a connected representation-finite
`K`-algebra `A` of dimension `5m` with exactly `5m` isomorphism classes of indecomposable left
modules, all finite-dimensional, exceptional, and of projective dimension at most `2`, admitting
a cycle of length `m` of nonzero non-isomorphisms in `ind(A)` (hence `dim_K A = 10` and a short
cycle of length `2` at `m = 2`). -/
theorem exists_nakayama_counterexample_family (K : Type u) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A),
      Module.Finite K A ∧
      Module.finrank K A = 5 * m ∧
      IsConnectedRing A ∧
      HasExactIndecomposableCount K A (5 * m) ∧
      AllIndecomposablesExceptional K A ∧
      ∃ M : Fin (m + 1) → ModuleCat.{u} A,
        (∀ i, FiniteIndecomposable K (M i)) ∧
        Nonempty (M 0 ≅ M (Fin.last m)) ∧
        ∀ i : Fin m, ∃ f : M i.castSucc ⟶ M i.succ, f ≠ 0 ∧ ¬ IsIso f := by
  obtain ⟨hfr, hfin⟩ := nakAlg_finrank K m
  refine ⟨NakAlg K m, inferInstance, inferInstance, hfin, hfr, nakAlg_connected K hm,
    ?_, ?_, ?_⟩
  · let eqv : Fin (5 * m) ≃ Fin 5 × Fin m := finProdFinEquiv.symm
    refine ⟨fun k => nakInd K m (eqv k), fun k => ?_, fun k l h => ?_, fun M hM => ?_⟩
    · have hp := nakInd_props K hm (eqv k)
      exact ⟨hp.1, hp.2.1⟩
    · exact eqv.injective (nakInd_pairwise_noniso K hm (eqv k) (eqv l) h)
    · obtain ⟨idx, hiso⟩ := nakAlg_classify_indecomposable K hm M hM.2
      refine ⟨eqv.symm idx, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hiso
  · intro M hM
    obtain ⟨idx, ⟨e⟩⟩ := nakAlg_classify_indecomposable K hm M hM
    obtain ⟨hf, _, hend, hext, hpdim⟩ := nakInd_props K hm idx
    exact ⟨finite_of_iso e hf, scalar_end_of_iso e hend,
      fun i hi => subsingleton_ext_of_iso e i (hext i hi),
      fun Y i hi => subsingleton_ext_of_iso_left e Y i (hpdim Y i hi)⟩
  · let cycIdx : Fin (m + 1) → Fin m := fun i =>
      ⟨(m - i.1 % m) % m, Nat.mod_lt _ (by omega)⟩
    refine ⟨fun i => nakInd K m (4, cycIdx i), fun i => ?_, ?_, fun i => ?_⟩
    · have hp := nakInd_props K hm (4, cycIdx i)
      exact ⟨hp.1, hp.2.1⟩
    · have h0m : cycIdx 0 = cycIdx (Fin.last m) := by
        apply Fin.ext; simp [cycIdx, Fin.last]
      exact ⟨eqToIso (by dsimp only; rw [h0m])⟩
    · have hstep : fnext (cycIdx i.succ) = cycIdx i.castSucc := by
        apply Fin.ext
        have hi : i.1 < m := i.2
        simp only [fnext, cycIdx, Fin.val_succ, Fin.val_castSucc]
        by_cases h1 : i.1 = 0
        · have h1m : 1 < m := by omega
          have hm1 : m - 1 < m := by omega
          rw [h1, zero_add, Nat.mod_eq_of_lt h1m, Nat.mod_eq_of_lt hm1,
            show m - 1 + 1 = m by omega, Nat.mod_self, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
        · by_cases h2 : i.1 + 1 = m
          · have h1m : 1 < m := by omega
            rw [h2, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h1m,
              Nat.mod_eq_of_lt hi, show m - i.1 = 1 by omega, Nat.mod_eq_of_lt h1m]
          · have hlt1 : i.1 + 1 < m := by omega
            have hlt2 : m - (i.1 + 1) < m := by omega
            have hlt3 : m - i.1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt2,
              Nat.mod_eq_of_lt hlt3, show m - (i.1 + 1) + 1 = m - i.1 by omega,
              Nat.mod_eq_of_lt hlt3]
      change ∃ f : ModuleCat.of (NakAlg K m) (NakP1 K m (cycIdx i.castSucc)) ⟶
          ModuleCat.of (NakAlg K m) (NakP1 K m (cycIdx i.succ)), f ≠ 0 ∧ ¬ IsIso f
      rw [← hstep]
      exact nakP1_step_hom K (cycIdx i.succ)

/-- Strictly triangular (acyclic-quiver) counterexample: for every field `K : Type u`, there
exists an `11`-dimensional connected strictly triangular `K`-algebra `B` on `5` vertices,
representation-finite with exactly `14` isomorphism classes of indecomposable left modules,
all finite-dimensional, exceptional, and of projective dimension at most `2`, admitting a
short cycle of length `2` of nonzero non-isomorphisms in `ind(B)` (and hence not
representation-directed). -/
theorem exists_triangular_counterexample (K : Type u) [Field K] :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra K B),
      Module.Finite K B ∧
      Module.finrank K B = 11 ∧
      IsConnectedRing B ∧
      IsStrictlyTriangular K B 5 ∧
      HasExactIndecomposableCount K B 14 ∧
      AllIndecomposablesExceptional K B ∧
      HasShortIndecomposableCycle K B ∧
      HasIndecomposableCycle K B := by
  obtain ⟨hfr, hfin⟩ := triAlg_finrank K
  have hfi : ∀ k : Fin 14, FiniteIndecomposable K (triInd K k) := fun k =>
    ⟨triRep_finite K (triCfg k),
      indecomposable_of_scalar_end (TriRep K (triCfg k)) (triInd_scalar_end K k)⟩
  obtain ⟨hf, hg⟩ := triAlg_short_cycle K
  have hshort : HasShortIndecomposableCycle K (TriAlg K) :=
    ⟨triInd K 13, triInd K 11, hfi 13, hfi 11, hf, hg⟩
  have hcyc : HasIndecomposableCycle K (TriAlg K) := by
    refine ⟨2, by omega, fun i => match i with
      | 0 => triInd K 13 | 1 => triInd K 11 | 2 => triInd K 13,
      fun i => by fin_cases i <;> first | exact hfi 13 | exact hfi 11,
      ⟨Iso.refl _⟩, fun i => ?_⟩
    fin_cases i
    · exact hf
    · exact hg
  refine ⟨TriAlg K, inferInstance, inferInstance, hfin, hfr, triAlg_connected K,
    ⟨triIdem K, triAlg_strictly_triangular K⟩,
    ⟨triInd K, hfi, triInd_pairwise_noniso K, fun M hM =>
      triAlg_classify_indecomposable K M hM.2⟩,
    fun M hM => ?_, hshort, hcyc⟩
  obtain ⟨k, ⟨e⟩⟩ := triAlg_classify_indecomposable K M hM
  obtain ⟨hext, hpdim⟩ := triInd_ext_props K k
  exact ⟨finite_of_iso e (triRep_finite K (triCfg k)),
    scalar_end_of_iso e (triInd_scalar_end K k),
    fun i hi => subsingleton_ext_of_iso e i (hext i hi),
    fun Y i hi => subsingleton_ext_of_iso_left e Y i (hpdim Y i hi)⟩

/-- Negative resolution of the representation-finite question of MathOverflow 335609 over every
field `K : Type u`: even for connected representation-finite finite-dimensional `K`-algebras
(indeed of dimension `10` with `10` indecomposables, or strictly triangular of dimension `11`
with `14` indecomposables), scalar endomorphisms and vanishing higher self-extensions on all
indecomposable modules do not imply representation-directedness. -/
theorem not_representation_directed_of_representation_finite (K : Type u) [Field K] :
    ¬ ∀ (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A],
      IsConnectedRing A →
      IsRepresentationFinite K A →
      (∀ M : ModuleCat.{u} A, FiniteIndecomposable K M →
        (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
        ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) →
      ¬ HasIndecomposableCycle K A := by
  intro hall
  obtain ⟨A, hR, hAlg, hFin, _, hConn, hCnt, hExc, M, hMfi, hMiso, hMf⟩ :=
    exists_nakayama_counterexample_family K 2 (le_refl 2)
  exact @hall A hR hAlg hFin hConn ⟨5 * 2, hCnt⟩
    (fun N hN => ⟨(hExc N hN.2).2.1, (hExc N hN.2).2.2.1⟩)
    ⟨2, by omega, M, hMfi, hMiso, hMf⟩

/-- Negative resolution of MathOverflow 335609: a finite-dimensional algebra over a field `K`
all of whose finite-dimensional indecomposable modules have scalar endomorphism rings and
vanishing `Ext^i(M, M)` for all `i > 0` need not be representation-directed. -/
theorem mathoverflow_335609 :
    ¬ (∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      (∀ M : ModuleCat.{u} A, FiniteIndecomposable K M →
        (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
        ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) →
      ¬ HasIndecomposableCycle K A) := by
  intro hall
  let K : Type u := ULift.{u} Bool
  obtain ⟨A, hR, hAlg, hFin, _, _, _, hExc, M, hMfi, hMiso, hMf⟩ :=
    exists_nakayama_counterexample_family K 2 (le_refl 2)
  exact @hall K A inferInstance hR hAlg hFin
    (fun N hN => ⟨(hExc N hN.2).2.1, (hExc N hN.2).2.2.1⟩)
    ⟨2, by omega, M, hMfi, hMiso, hMf⟩

end Mathoverflow335609

end
