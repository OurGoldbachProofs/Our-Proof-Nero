import Q484.Crystal.KahlerLinePD

namespace Q484.Crystal
open KaehlerDifferential Finset Polynomial
universe u
variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {I : Ideal A} (h : DividedPowers I)

def compatiblePD (x : A) : Prop :=
  ∀ n : ℕ, D R A (h.dpow (n+1) x) = h.dpow n x • D R A x

theorem compatiblePD_add {x y : A} (hx : x ∈ I) (hy : y ∈ I)
    (cx : compatiblePD R h x) (cy : compatiblePD R h y) :
    compatiblePD R h (x+y) := by
  intro n
  rw [h.dpow_add' hx hy, map_sum, h.dpow_add' hx hy, map_add, smul_add]
  simp only [Derivation.leibniz, sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [sum_range_succ', h.dpow_zero hx, Derivation.map_one_eq_zero, smul_zero, add_zero, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [cx i, Nat.succ_sub_succ_eq_sub, smul_smul, mul_comm]
  · rw [sum_range_succ, Nat.sub_self, h.dpow_zero hy, Derivation.map_one_eq_zero,
      smul_zero, add_zero, sum_smul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega, cy, smul_smul]

theorem compatiblePD_mul {x : A} (hx : x ∈ I) (cx : compatiblePD R h x) (a : A) :
    compatiblePD R h (a*x) := by
  intro n
  have hm := h.mul_dpow (m := 1) (n := n) hx
  rw [h.dpow_one hx, Nat.add_comm 1 n, Nat.choose_one_right] at hm
  rw [h.dpow_mul hx, h.dpow_mul hx, Derivation.leibniz, cx, Derivation.leibniz_pow,
    Derivation.leibniz, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul A, smul_add]
  congr 1
  · rw [pow_succ]
    module
  · calc
      _ = (a^n * (↑(n+1 : ℕ) * h.dpow (n+1) x)) • D R A a := by module
      _ = _ := by rw [← hm]; module

variable {R} {J : Ideal R} {g : DividedPowers J}

theorem compatiblePD_base (hf : DividedPowers.IsDPMorphism g h (algebraMap R A))
    {x : A} (hx : x ∈ J.map (algebraMap R A)) : compatiblePD R h x := by
  change x ∈ Submodule.span A ((algebraMap R A) '' (J : Set R)) at hx
  suffices x ∈ I ∧ compatiblePD R h x from this.2
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    refine ⟨hf.ideal_comp (Ideal.mem_map_of_mem _ hr), ?_⟩
    intro n
    rw [hf.dpow_comp r hr, Derivation.map_algebraMap, Derivation.map_algebraMap, smul_zero]
  | zero =>
    refine ⟨I.zero_mem, ?_⟩
    intro n
    rw [h.dpow_eval_zero (Nat.succ_ne_zero n), map_zero, smul_zero]
  | add x y _ _ hx hy =>
    exact ⟨I.add_mem hx.1 hy.1,compatiblePD_add R h hx.1 hy.1 hx.2 hy.2⟩
  | smul a x _ hx =>
    exact ⟨I.smul_mem a hx.1,compatiblePD_mul R h hx.1 hx.2 a⟩

noncomputable def linePrimitiveBase {K : Type*}
    (hf : DividedPowers.IsDPMorphism g h (algebraMap R A)) (z : K → A)
    (hz : ∀ i j, z j - z i ∈ J.map (algebraMap R A)) :
    PrimitiveSystem R R[X] A K :=
  linePrimitiveSystem h z (fun i j => hf.ideal_comp (hz i j))
    (fun i j => compatiblePD_base h hf (hz i j))

end Q484.Crystal
