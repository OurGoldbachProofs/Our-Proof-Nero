import Q484.MovingCompare.CorrectWord
import Q484.MovingCompare.CorrectionBudget
import Q484.MovingCompare.RightSplit
import Q484.Compression.ProductBounds

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]


variable {Ξ : Type}
variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}
    {bits r k d : ℕ} {B₀ T R₀ precision : ℝ}
    (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)

private theorem map_rank_le (f h : Ξ → ℕ) (w : List Ξ) (hb : ∀ a, f a ≤ h a) :
    (w.map f).sum ≤ (w.map h).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hb a) ih

def ShiftWord.correctCap (v : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d)
    (U : Matrix X X K) {dim cap pad : ℕ} {R B B₁ B₂ : ℝ}
    (hall : ∀ {Ω : Type} (word : List Ω) (model cost : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ) * R^31 ≤ dim * (B + B₁)) →
      (∀ a ∈ word, (cost a:ℝ) * R^31 ≤ dim * (B + B₁)) →
      (word.length:ℝ) ≤ B₂ * R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap)
    (hm : ∀ t u, ∀ a ∈ digits t u, ((v.error a).rank:ℝ) * R^31 ≤ dim * B)
    (hc : ∀ t u, ∀ a ∈ digits t u, (v.cost a:ℝ) * R^31 ≤ dim * B)
    (hl : ∀ t u, ((digits t u).length:ℝ) ≤ B₂ * R)
    (hb : 0 ≤ B₁) (hr : ((1-U).rank:ℝ) * R^31 ≤ dim * B₁)
    (hpad : Fintype.card ((v.H × v.A) × v.I) - Fintype.card X = pad) :
    ShiftWord τ g x (fun a => Z a * U) digits bits r B₀ T R₀ precision k d := by
  let φ := (orbitEmbedding τ g).toRingHom
  have h (a : Ξ) : ∃ L : Matrix X X ℂ,
      (Z a * U).map φ = (Z a).map φ - v.ε a - v.error a + L + v.ε a ∧
      L.rank ≤ (v.error a).rank + (1-U).rank :=
    right_split_one_sub (Z a) U φ (core := (Z a).map φ - v.ε a - v.error a)
      (error := v.error a) (ε := v.ε a) (by abel) le_rfl
  let L := fun a => (h a).choose
  refine { v with
    error := L
    q := cap
    w := cap
    split := ?_
    hmodel := ?_
    hgrid := ?_ }
  · intro t z hz a ha
    obtain ⟨he,hb⟩ := v.split t z hz a ha
    have hh : (Z a).map φ - v.ε a - v.error a = v.core a := by
      change (Z a).map (orbitEmbedding τ g) - v.ε a - v.error a = v.core a
      rw [he]
      abel
    exact ⟨(h a).choose_spec.1.trans (congrArg (fun Y => Y + L a + v.ε a) hh),hb⟩
  · intro t z _
    have hcap := (corrected_cap hall (digits t z) (fun a => (v.error a).rank) v.cost
      (hm t z) (hc t z) (hl t z) hb hr).1
    exact (map_rank_le (fun a => (L a).rank) (fun a => (v.error a).rank + (1-U).rank) (digits t z) (fun a => (h a).choose_spec.2)).trans hcap
  · intro t z _
    rw [hpad]
    exact (corrected_cap hall (digits t z) (fun a => (v.error a).rank) v.cost
      (hm t z) (hc t z) (hl t z) hb hr).2

end
end Q484.MovingCompare
