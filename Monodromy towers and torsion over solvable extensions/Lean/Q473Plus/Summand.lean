import Q473Plus.IntegralTypes

noncomputable section
namespace Q473Plus
open Matrix
variable {p : ℕ} [Fact p.Prime] {N M : Type} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M]

theorem unit_of_residue_one (a : Matrix N N ℤ_[p])
    (h : a.map PadicInt.toZMod = 1) : IsUnit a.det := by
  have e : PadicInt.toZMod a.det = 1 := by
    rw [RingHom.map_det]
    change (a.map PadicInt.toZMod).det = 1
    rw [h, Matrix.det_one]
  by_contra hn
  have hk : a.det ∈ RingHom.ker PadicInt.toZMod := by
    rw [PadicInt.ker_toZMod]
    exact hn
  exact one_ne_zero (e.symm.trans (RingHom.mem_ker.mp hk))

theorem retract_unit (b : Matrix M N ℤ_[p]) (r s : Matrix N M ℤ_[p])
    (hr : r * b = 1) (hs : r.map PadicInt.toZMod = s.map PadicInt.toZMod) :
    IsUnit (s * b).det := by
  apply unit_of_residue_one
  rw [Matrix.map_mul, ← hs, ← Matrix.map_mul, hr, Matrix.map_one] <;> simp

theorem conjugacy_of_intertwining {G : Type*} [Group G] (H J : Subgroup G) (a : G)
    (f : ∀ x ∈ H, ∃ y ∈ J, a * x = y * a)
    (g : ∀ y ∈ J, ∃ x ∈ H, a * x = y * a) :
    ∃ e : H ≃* J, ∀ x, a * x.val = (e x).val * a := by
  let t : H →* J := (MulAut.conj a).toMonoidHom.comp H.subtype |>.codRestrict J (by
    intro x
    obtain ⟨y,hy,eq⟩ := f x x.property
    change a * x.val * a⁻¹ ∈ J
    rwa [eq, mul_inv_cancel_right])
  have eq (x : H) : a * x.val = (t x).val * a := by
    change a * x.val = a * x.val * a⁻¹ * a
    simp [mul_assoc]
  refine ⟨MulEquiv.ofBijective t ⟨?_,?_⟩, eq⟩
  · intro x y h
    exact Subtype.ext (mul_left_cancel ((eq x).trans (by rw [h, ← eq])))
  · intro y
    obtain ⟨x,hx,he⟩ := g y y.property
    exact ⟨⟨x,hx⟩, Subtype.ext (mul_right_cancel ((eq ⟨x,hx⟩).symm.trans he))⟩

end Q473Plus
