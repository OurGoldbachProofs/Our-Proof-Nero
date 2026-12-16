import Mathlib
namespace Q473Plus.Lie.Nearby
open Matrix
variable {V F I : Type} [CommRing V] [Field F] [Algebra V F] [Fintype I] [DecidableEq I]

theorem frame_integral (P Q : Matrix I I F) (inv : P * Q = 1)
    (Z : Submodule V (I → F))
    (full : ∀ j, (fun i => (1 : Matrix I I F) i j) ∈ Z)
    (sp : Z ≤ Submodule.span V (Set.range (fun j => fun i => Q i j))) :
    ∀ i j, IsLocalization.IsInteger V (P i j) := by
  have h : ∀ z ∈ Submodule.span V (Set.range (fun j => fun i => Q i j)),
      ∀ i, ∃ v : V, algebraMap V F v = (P *ᵥ z) i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨j,rfl⟩ := h
      intro i
      refine ⟨if i = j then 1 else 0,?_⟩
      change _ = (P * Q) i j
      rw [inv]
      by_cases e : i = j <;> simp [Matrix.one_apply,e]
    | zero => exact fun _ => ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      intro i
      obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := hy i
      exact ⟨a+b,by rw [map_add,ha,hb,Matrix.mulVec_add,Pi.add_apply]⟩
    | smul c x _ hx =>
      intro i
      obtain ⟨a,ha⟩ := hx i
      refine ⟨c*a,?_⟩
      rw [map_mul,ha,Matrix.mulVec_smul,Pi.smul_apply,Algebra.smul_def]
  intro i j
  obtain ⟨a,ha⟩ := h _ (sp (full j)) i
  change algebraMap V F a = (P * (1 : Matrix I I F)) i j at ha
  rw [mul_one] at ha
  exact ⟨a,ha⟩

theorem frame_denominator (δ : V) (Q : Matrix I I F) (Z : Submodule V (I → F))
    (den : ∀ w ∈ Z, ∀ i, IsLocalization.IsInteger V ((δ • w) i))
    (mem : ∀ j, (fun i => Q i j) ∈ Z) :
    ∀ i j, IsLocalization.IsInteger V (algebraMap V F δ * Q i j) := by
  intro i j
  simpa only [Pi.smul_apply,Algebra.smul_def] using den _ (mem j) i
end Q473Plus.Lie.Nearby
