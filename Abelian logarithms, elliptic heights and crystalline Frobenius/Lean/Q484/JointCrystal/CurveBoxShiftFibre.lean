import Q484.JointCrystal.CurveBoxShiftUniform
import Q484.JointCrystal.CurveBoxFibre

namespace Q484.JointCrystal

set_option maxHeartbeats 1600000

theorem curveBoxShiftFibre {A D G J K V : Type} [AddCommGroup A]
    [AddCommGroup D] [AddCommGroup G] [Field K] [AddCommGroup V]
    (a₀ b₀ : A) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (ne₀ : a₀ ≠ b₀) (op₀ : a₀ ≠ -b₀) (i : (J → Additive Kˣ) →+ G) (p : G →+ V)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y) (hp : Function.Surjective p)
    (T : A →+ V) (l : D →+ V) (s : A →+ G) (hs : ∀ a, p (s a) = T a)
    (c : G → J → K) (H : A → D → J → K)
    (h0 : ∀ a, a ≠ 0 → ∀ j, c (s a) j = H a 0 j)
    (nz : ∀ a, a ≠ 0 → ∀ z j, H a z j ≠ 0)
    (hn : ∀ a, a ≠ 0 → ∀ z y, p y = T a + l z → ∀ j, c y j ≠ 0)
    (he : ∀ a, a ≠ 0 → ∀ z y, p y = T a + l z → ∀ t j,
      c (y + i t) j = c y j * ((t j).toMul : K))
    (add : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
      ∀ z w u v, p u = T a + l z → p v = T b + l w →
      (∀ j, c u j = H a z j) → (∀ j, c v j = H b w j) →
      ∀ j, c (u+v) j = H (a+b) (z+w) j) :
    ∃ e : D →+ G, (∀ z, p (e z) = l z) ∧
      ∀ a, a ≠ 0 → ∀ z j, c (s a + e z) j = H a z j := by
  classical
  have lift (a : A) (ha : a ≠ 0) (z : D) :=
    curveBoxFibre i p hex _ (hp (T a + l z)) c (hn a ha z) (he a ha z) _ (nz a ha z)
  let f : A → D → G := fun a z => if ha : a ≠ 0 then (lift a ha z).choose else 0
  have spec (a : A) (ha : a ≠ 0) (z : D) :
      p (f a z) = T a + l z ∧ ∀ j, c (f a z) j = H a z j := by
    rw [show f a z = (lift a ha z).choose from dif_pos ha]
    exact (lift a ha z).choose_spec.1
  have zero (a : A) (ha : a ≠ 0) : f a 0 = s a :=
    (lift a ha 0).unique (spec a ha 0) ⟨by rw [hs,map_zero,add_zero],h0 a ha⟩
  have law : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
      ∀ z w, f a z + f b w = f (a+b) (z+w) := by
    intro a b ha hb ne op z w
    have h : a+b ≠ 0 := fun eq => op (eq_neg_of_add_eq_zero_left eq)
    apply (lift (a+b) h (z+w)).unique _ (spec _ h _)
    obtain ⟨pa,ca⟩ := spec a ha z
    obtain ⟨pb,cb⟩ := spec b hb w
    exact ⟨by rw [map_add,pa,pb,map_add,map_add]; abel,add a b ha hb ne op z w _ _ pa pb ca cb⟩
  obtain ⟨e,h,_⟩ := curveBoxShiftUniform a₀ b₀ ha₀ hb₀ ne₀ op₀ f law
  have eq (a : A) (ha : a ≠ 0) (z : D) : f a z = s a + e z := by rw [h a ha,zero a ha]
  refine ⟨e,?_,fun a ha z j => by rw [← eq a ha]; exact (spec a ha z).2 j⟩
  intro z
  have H' := (spec a₀ ha₀ z).1
  rw [eq a₀ ha₀,map_add,hs] at H'
  exact add_left_cancel H'

end Q484.JointCrystal
