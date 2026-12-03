module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic

open CategoryTheory CategoryTheory.Limits

universe u

@[expose] public section

namespace Mathoverflow335609

def FiniteIndecomposable (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    (M : ModuleCat.{u} A) : Prop :=
  Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj M) ∧ Indecomposable M

def HasIndecomposableCycle (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ M : Fin (n + 1) → ModuleCat.{u} A,
      (∀ i, FiniteIndecomposable K (M i)) ∧
      Nonempty (M 0 ≅ M (Fin.last n)) ∧
      ∀ i : Fin n, ∃ f : M i.castSucc ⟶ M i.succ, f ≠ 0 ∧ ¬ IsIso f

def HasShortIndecomposableCycle (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ M N : ModuleCat.{u} A,
    FiniteIndecomposable K M ∧
    FiniteIndecomposable K N ∧
    (∃ f : M ⟶ N, f ≠ 0 ∧ ¬ IsIso f) ∧
    (∃ g : N ⟶ M, g ≠ 0 ∧ ¬ IsIso g)

def HasExactIndecomposableCount (K A : Type u) [Field K] [Ring A] [Algebra K A] (d : ℕ) : Prop :=
  ∃ I : Fin d → ModuleCat.{u} A,
    (∀ k, FiniteIndecomposable K (I k)) ∧
    (∀ k l, Nonempty (I k ≅ I l) → k = l) ∧
    ∀ M : ModuleCat.{u} A, FiniteIndecomposable K M → ∃ k, Nonempty (M ≅ I k)

def IsRepresentationFinite (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ d : ℕ, HasExactIndecomposableCount K A d

def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, (∀ x : A, e * x = x * e) → e * e = e → e = 0 ∨ e = 1

def IsStrictlyTriangular (K A : Type u) [Field K] [Ring A] [Algebra K A] (n : ℕ) : Prop :=
  ∃ e : Fin n → A,
    (∑ i : Fin n, e i) = 1 ∧
    (∀ i, e i ≠ 0) ∧
    (∀ i, e i * e i = e i) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧
    (∀ (i : Fin n) (x : A), ∃ c : K, e i * x * e i = algebraMap K A c * e i) ∧
    (∀ i j : Fin n, j < i → ∀ x : A, e j * x * e i = 0)

def AllIndecomposablesExceptional (K A : Type u) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∀ M : ModuleCat.{u} A, Indecomposable M →
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K A)).obj M) ∧
    (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) ∧
    (∀ (Y : ModuleCat.{u} A) (i : ℕ), 2 < i → Subsingleton (Abelian.Ext M Y i))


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
        ∀ i : Fin m, ∃ f : M i.castSucc ⟶ M i.succ, f ≠ 0 ∧ ¬ IsIso f := sorry

theorem exists_triangular_counterexample (K : Type u) [Field K] :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra K B),
      Module.Finite K B ∧
      Module.finrank K B = 11 ∧
      IsConnectedRing B ∧
      IsStrictlyTriangular K B 5 ∧
      HasExactIndecomposableCount K B 14 ∧
      AllIndecomposablesExceptional K B ∧
      HasShortIndecomposableCycle K B ∧
      HasIndecomposableCycle K B := sorry

theorem not_representation_directed_of_representation_finite (K : Type u) [Field K] :
    ¬ ∀ (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A],
      IsConnectedRing A →
      IsRepresentationFinite K A →
      (∀ M : ModuleCat.{u} A, FiniteIndecomposable K M →
        (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
        ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) →
      ¬ HasIndecomposableCycle K A := sorry

theorem mathoverflow_335609 :
    ¬ (∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      (∀ M : ModuleCat.{u} A, FiniteIndecomposable K M →
        (∀ f : M ⟶ M, ∃ c : K, ∀ v : M, f v = (algebraMap K A c) • v) ∧
        ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext M M i)) →
      ¬ HasIndecomposableCycle K A) := sorry

end Mathoverflow335609

end
