import Mathlib

/-! The part of the spectral axioms needed for Appendix B.2 over a field.
The tensor operation and local restriction have the same finite coordinate
formulas over the rational and complex numbers. -/

namespace Q484.Perimeter.Scalar
open scoped Classical
noncomputable section

variable {𝕜 : Type} [Field 𝕜] {S : Type} [Fintype S]

def contractSites {d e : S → Type} [∀ i, Fintype (e i)]
    (A : ∀ i, Matrix (d i) (e i) 𝕜) (T : (∀ i, e i) → 𝕜)
    (x : ∀ i, d i) : 𝕜 :=
  ∑ y : ∀ i, e i, (∏ i, A i (x i) (y i)) * T y

def siteProduct {J : Type} [Fintype J] {d : J → S → Type}
    (T : ∀ j, (∀ i, d j i) → 𝕜) (x : ∀ i, ∀ j, d j i) : 𝕜 :=
  ∏ j, T j (fun i => x i j)

def fullDiagonal (I : Set S) (D : Type) (x : ∀ i : S, i ∈ I → D) : 𝕜 :=
  if ∃ a : D, ∀ i (h : i ∈ I), x i h = a then 1 else 0

structure OrdinarySystem (𝕜 S : Type) [Field 𝕜] [Fintype S] where
  value : ∀ (d : S → Type) [∀ i, Fintype (d i)], ((∀ i, d i) → 𝕜) → ℝ
  unit : ∀ c : 𝕜, c ≠ 0 → value (fun _ => Unit) (fun _ => c) = 1
  mono : ∀ (d e : S → Type) [∀ i, Fintype (d i)] [∀ i, Fintype (e i)]
    (M : ∀ i, Matrix (d i) (e i) 𝕜) V, value d (contractSites M V) ≤ value e V
  mult : ∀ (J : Type) [Fintype J] [DecidableEq J] (d : J → S → Type)
    [∀ j i, Fintype (d j i)] (V : ∀ j, (∀ i, d j i) → 𝕜),
    value (fun i => ∀ j, d j i) (siteProduct V) = ∏ j, value (d j) (V j)

variable {D E : S → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

theorem OrdinarySystem.pullback_le (P : OrdinarySystem 𝕜 S) (f : ∀ i, D i → E i)
    (T : (∀ i, E i) → 𝕜) :
    P.value D (fun x => T (fun i => f i (x i))) ≤ P.value E T := by
  let A : ∀ i, Matrix (D i) (E i) 𝕜 := fun i x y => if f i x = y then 1 else 0
  have h : contractSites A T = fun x => T (fun i => f i (x i)) := by
    funext x
    unfold contractSites
    rw [Finset.sum_eq_single (fun i => f i (x i))]
    · simp [A]
    · intro y _ hy
      have hn : ¬ ∀ i, f i (x i) = y i := fun h => hy (funext h).symm
      obtain ⟨i, hi⟩ := not_forall.mp hn
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, hi]), zero_mul]
    · simp
  rw [← h]
  exact P.mono D E A T

theorem OrdinarySystem.relabel (P : OrdinarySystem 𝕜 S) (f : ∀ i, D i ≃ E i)
    (T : (∀ i, E i) → 𝕜) :
    P.value D (fun x => T (fun i => f i (x i))) = P.value E T := by
  apply le_antisymm (P.pullback_le (D := D) (E := E) (fun i => f i) T)
  simpa only [Equiv.apply_symm_apply] using
    P.pullback_le (D := E) (E := D) (fun i => (f i).symm)
      (fun x => T (fun i => f i (x i)))

theorem fullDiagonal_positive (P : OrdinarySystem 𝕜 S)
    (I : Set S) (D : Type) [Fintype D] [Nonempty D] :
    0 < P.value (fun i => i ∈ I → D) (fullDiagonal I D) := by
  obtain ⟨a⟩ := ‹Nonempty D›
  have hp := P.pullback_le (D := fun _ => Unit) (E := fun i => i ∈ I → D)
    (fun _ _ _ => a) (fullDiagonal I D)
  have h : fullDiagonal (𝕜 := 𝕜) I D (fun _ _ => a) = 1 :=
    ite_eq_left ⟨a, fun _ _ => rfl⟩
  simp only [h, P.unit 1 one_ne_zero] at hp
  exact zero_lt_one.trans_le hp

structure WholePlane (𝕜 : Type) [Field 𝕜] (Δ : Set (ℝ × ℝ) → ℝ) where
  atSites : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ),
    Function.Injective p → 0 < Δ (Set.range p) → OrdinarySystem 𝕜 S

def WholePlane.diagonals {Δ : Set (ℝ × ℝ) → ℝ} (P : WholePlane 𝕜 Δ) : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (I : Set S), I.Nonempty →
    ∀ (D : Type) [Fintype D] [Nonempty D],
      Δ (Set.range p) * (Real.log ((P.atSites S p hp ap).value
        (fun i => i ∈ I → D) (fullDiagonal I D)) / Real.log 2) =
        Δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2)

end
end Q484.Perimeter.Scalar
