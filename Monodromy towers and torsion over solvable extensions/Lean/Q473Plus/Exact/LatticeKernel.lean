import Q473Plus.Exact.Residual
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] (a : G →* Module.End ℚ_[p] V)
    (L : Submodule ℤ_[p] V) (st : ∀ g x, x ∈ L → a g x ∈ L)

def congruentOn (n : ℕ) (g : G) : Prop :=
  ∀ x ∈ L, ∃ y ∈ L, a g x - x = (p : ℚ_[p])^n • y

include st in
theorem congruent_mul {n : ℕ} {g h : G} (hg : congruentOn a L n g)
    (hh : congruentOn a L n h) : congruentOn a L n (g*h) := by
  intro x hx
  obtain ⟨y,hy,ey⟩ := hg (a h x) (st _ _ hx)
  obtain ⟨z,hz,ez⟩ := hh x hx
  refine ⟨y+z,L.add_mem hy hz,?_⟩
  rw [map_mul,mul_apply_eq_comp,smul_add,← ey,← ez]
  abel

def latticeKernel (n : ℕ) (stable : ∀ g x, x ∈ L → a g x ∈ L) : Subgroup G where
  carrier := {g | congruentOn a L n g}
  one_mem' := by intro x hx;exact ⟨0,L.zero_mem,by simp⟩
  mul_mem' := fun hg hh => congruent_mul a L stable hg hh
  inv_mem' := by
    intro g hg x hx
    obtain ⟨y,hy,ey⟩ := hg (a g⁻¹ x) (stable _ _ hx)
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at ey
    exact ⟨-y,L.neg_mem hy,by rw [smul_neg,← ey,neg_sub];rfl⟩

include st in
theorem lattice_comm (n : ℕ) :
    ⁅latticeKernel a L n st,latticeKernel a L 1 st⁆ ≤ latticeKernel a L (n+1) st := by
  apply Subgroup.commutator_le.mpr
  intro g hg h hh x hx
  let z := a (g⁻¹*h⁻¹) x
  have hz : z ∈ L := st _ _ hx
  obtain ⟨u,hu,eu⟩ := hg z hz
  obtain ⟨v,hv,ev⟩ := hh z hz
  obtain ⟨b,hb,eb⟩ := hg v hv
  obtain ⟨c,hc,ec⟩ := hh u hu
  refine ⟨b-c,L.sub_mem hb hc,?_⟩
  have back : a h (a g z) = x := by
    unfold z
    rw [← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul]
    simp [mul_assoc]
  change a (g*h*g⁻¹*h⁻¹) x - x = _
  rw [mul_assoc (g*h),map_mul,mul_apply_eq_comp,map_mul,mul_apply_eq_comp]
  change a g (a h z) - x = _
  conv_lhs => rhs;rw [← back]
  rw [sub_eq_iff_eq_add.mp ev, sub_eq_iff_eq_add.mp eu,map_add,map_add,map_smul,map_smul,
    sub_eq_iff_eq_add.mp eb,sub_eq_iff_eq_add.mp ec,sub_eq_iff_eq_add.mp eu,
    sub_eq_iff_eq_add.mp ev,smul_add,smul_add,smul_sub,← mul_smul,← mul_smul,
    pow_one,mul_comm (p : ℚ_[p]),pow_succ]
  abel
end Q473Plus.Exact
