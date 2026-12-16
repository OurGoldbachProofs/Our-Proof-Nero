import Q484.Curve.StollGeometry

namespace Q484.Curve
open Module

/-- A hyperplane separating two distinct projective points, expressed
in homogeneous coordinates without choosing an affine chart. -/
theorem stoll_separate {k Y I : Type*} [Field k] (v : Y → I → k)
    (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    (y z : Y) (hne : y ≠ z) :
    ∃ l : (I → k) →ₗ[k] k, l (v y) = 0 ∧ l (v z) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v y i ≠ 0 := by
    by_contra! h
    exact nonzero y (funext h)
  by_contra! h
  apply hne
  apply separate y z (v z i / v y i)
  funext j
  let l : (I → k) →ₗ[k] k :=
    v y i • LinearMap.proj j - v y j • LinearMap.proj i
  have hz := h l (by change v y i * v y j - v y j * v y i = 0; ring)
  change v y i * v z j - v y j * v z i = 0 at hz
  change v z j = v z i / v y i * v y j
  rw [div_mul_eq_mul_div,eq_div_iff hi,mul_comm (v z j),mul_comm (v z i)]
  exact sub_eq_zero.mp hz

/-- §12.2. The divisor input is uniform over sections nonzero on the
curve. The pullbacks for all fibres are selected by the proof. -/
theorem stoll_pullbacks {k Y X I : Type*} [Field k]
    (u : X → Y) (moving : ∀ y, ∃ x, y ≠ u x)
    (v : Y → I → k) (nonzero : ∀ y, v y ≠ 0)
    (separate : ∀ y z, ∀ a : k, v z = a • v y → y = z)
    (degree : ℕ)
    (divisor : ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v (u x)) ≠ 0) →
      ∃ D : X →₀ ℕ, (∀ x, D x ≠ 0 ↔ l (v (u x)) = 0) ∧
        ∑ x ∈ D.support, D x = degree) :
    ∃ D : Y → X →₀ ℕ, (∀ y x, u x = y → x ∈ (D y).support) ∧
      ∀ y, ∑ x ∈ (D y).support, D y x = degree := by
  classical
  choose x hx using moving
  choose l hy hn using fun y => stoll_separate v nonzero separate y (u (x y)) (hx y)
  choose D hd ht using fun y => divisor (l y) ⟨x y,hn y⟩
  refine ⟨D,?_,ht⟩
  intro y a ha
  rw [Finsupp.mem_support_iff,hd,ha,hy]

theorem stoll_moving {A X Y : Type*} [AddCommGroup A] [AddCommGroup Y]
    [TopologicalSpace A] [TopologicalSpace Y] [T1Space Y]
    (f : X → A) (q : A →+ Y) (hq : Continuous q) (surj : Function.Surjective q)
    (dim : ∃ S : Set Y, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite)
    (generate : ∀ H : AddSubgroup A, IsClosed (H : Set A) →
      (∀ x y, f x - f y ∈ H) → H = ⊤) :
    ∀ y, ∃ x, y ≠ q (f x) := by
  intro y
  by_contra! h
  have hk : q.ker = ⊤ := by
    apply generate _ ((show IsClosed ({0} : Set Y) from isClosed_singleton).preimage hq)
    intro x z
    rw [AddMonoidHom.mem_ker,map_sub,← h x,← h z,sub_self]
  obtain ⟨S,_,_,inf⟩ := dim
  apply inf
  apply (Set.finite_singleton (0 : Y)).subset
  intro z _
  obtain ⟨a,rfl⟩ := surj z
  exact AddMonoidHom.mem_ker.mp (show a ∈ q.ker by rw [hk]; trivial)

end Q484.Curve


