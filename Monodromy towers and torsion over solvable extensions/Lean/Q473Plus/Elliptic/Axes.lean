import Q473Plus.Elliptic.Sandwich
import Q473Plus.Elliptic.Bounded

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact
variable {R G : Type*} [CommRing R] [Group G]

def axes (L : Submodule R (Triple R)) (c : R) : Prop :=
  (c,0,0) ∈ L ∧ (0,c,0) ∈ L ∧ (0,0,c) ∈ L

theorem axes_of_square_zero (L : Submodule R (Triple R)) (c : R)
    (h : ∀ x : Triple R, matrix x * matrix x = 0 → c • x ∈ L) : axes L c := by
  have e : ((0,c,0) : Triple R) ∈ L := by
    simpa using h (0,1,0) (by ext i j; fin_cases i <;> fin_cases j <;> simp [matrix])
  have f : ((0,0,c) : Triple R) ∈ L := by
    simpa using h (0,0,1) (by ext i j; fin_cases i <;> fin_cases j <;> simp [matrix])
  have u := h (1,1,-1) (by ext i j; fin_cases i <;> fin_cases j <;> simp [matrix])
  exact ⟨by simpa using L.add_mem (L.sub_mem u e) f,e,f⟩

theorem axes_step (C : Chart R G) (H : Subgroup G) {c : R} (h : axes (moduleOf C H) c) :
    axes (moduleOf C ⁅H,H⁆) (8*c^2) := by
  have gen {x y : Triple R} (hx : x ∈ moduleOf C H) (hy : y ∈ moduleOf C H) :
      (2 : R) • ((2 : R) • comm x y) ∈ moduleOf C ⁅H,H⁆ :=
    lower C H (mem_times.mpr ⟨_,mem_times.mpr ⟨_,inD hx hy,rfl⟩,rfl⟩)
  obtain ⟨a,b,d⟩ := h
  refine ⟨?_,?_,?_⟩
  · convert (moduleOf C ⁅H,H⁆).smul_mem (2 : R) (gen b d) using 1
    ext <;> simp [comm] <;> ring
  · convert gen a b using 1
    ext <;> simp [comm] <;> ring
  · convert gen d a using 1
    ext <;> simp [comm] <;> ring

theorem axes_all [IsDomain R] [CharZero R] (C : Chart R G) {c : R}
    (hc : c ≠ 0) (h : axes (moduleOf C ⊤) c) (j : ℕ) :
    ∃ d : R, d ≠ 0 ∧ axes (moduleOf C (Subgroup.derivedSeries G j)) d := by
  induction j with
  | zero => exact ⟨c,hc,h⟩
  | succ j ih =>
    obtain ⟨d,hd,ha⟩ := ih
    rw [Subgroup.derivedSeries_succ]
    exact ⟨8*d^2,mul_ne_zero (by norm_num) (pow_ne_zero _ hd),axes_step C _ ha⟩

end Q473Plus.Elliptic.Theta
