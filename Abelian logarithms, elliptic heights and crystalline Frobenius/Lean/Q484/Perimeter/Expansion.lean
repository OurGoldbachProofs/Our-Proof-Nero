import Q484.Perimeter.Chord
import Q484.Perimeter.Segment
import Q484.Perimeter.Hull
import Q484.Tensor.ProjectionPlanar

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral

/-- A geometric certificate. A fan step attaches a triangle along a chord
which meets every segment from the new vertex to an old site. -/
inductive Expansion : Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop
  | same {s t : Set (ℝ × ℝ)} (hs : s.Finite) (ns : s.Nonempty)
      (ht : t.Finite) (nt : t.Nonempty) (h : convexHull ℝ s = convexHull ℝ t) :
      Expansion s t
  | fan {s : Set (ℝ × ℝ)} {a b x : ℝ × ℝ} (hs : s.Finite)
      (ha : a ∈ s) (hb : b ∈ s)
      (cross : ∀ y ∈ s, ∃ z, z ∈ segment ℝ x y ∧ z ∈ segment ℝ a b) :
      Expansion s (insert x s)
  | trans {s t u} (st : Expansion s t) (tu : Expansion t u) : Expansion s u

theorem chord_increment {s : Set (ℝ × ℝ)} {a b x : ℝ × ℝ} (hs : s.Finite)
    (ha : a ∈ s) (hb : b ∈ s)
    (cross : ∀ y ∈ s, ∃ z, z ∈ segment ℝ x y ∧ z ∈ segment ℝ a b) :
    δ (insert x s) - δ s =
      (cartesianLength a x + cartesianLength b x - cartesianLength a b) / 2 := by
  have eq : (fun θ => width (insert x s) θ - width s θ) =
      (fun θ => width (insert x {a,b}) θ - width {a,b} θ) :=
    funext (chord_projection hs ha hb cross)
  have eq' : δ (insert x s) - δ s = δ {x,a,b} - δ {a,b} := by
    unfold δ
    rw [← sub_div, ← sub_div,
      ← intervalIntegral.integral_sub (width_integrable _ (hs.insert x)) (width_integrable _ hs),
      ← intervalIntegral.integral_sub (width_integrable {x,a,b} (by simp))
        (width_integrable {a,b} (by simp)), eq]
  have symm (p q : ℝ × ℝ) : cartesianLength p q = cartesianLength q p := by
    unfold cartesianLength
    congr 1
    ring
  rw [eq', δ_triple, δ_pair, symm x a, symm b a]
  ring

theorem Expansion.deficit {price : Set (ℝ × ℝ) → ℝ}
    (mono : ∀ {s t : Set (ℝ × ℝ)}, s.Finite → t.Finite → s ⊆ t → price s ≤ price t)
    (tri : ∀ a b x, 2 * price {a,b,x} ≤
      cartesianLength a b + cartesianLength a x + cartesianLength b x)
    (inc : ∀ {s : Set (ℝ × ℝ)} {a b x}, s.Finite → a ∈ s → b ∈ s →
      price (insert x s) - price s ≤ price {a,b,x} - cartesianLength a b)
    {s t} (chain : Expansion s t) : δ s - price s ≤ δ t - price t := by
  induction chain with
  | same hs ns ht nt h =>
    rw [δ_hull _ _ hs ns ht nt h, hull_invariant price mono (segment_insert_eq mono tri (fun hs ha hb _ => inc hs ha hb)) hs ht h]
  | @fan s a b x hs ha hb cross =>
    linarith only [chord_increment hs ha hb cross, tri a b x, inc (x := x) hs ha hb]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end Q484.Perimeter

