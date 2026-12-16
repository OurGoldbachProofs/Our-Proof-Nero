import Q473Plus.SingleLayerOrder
import Q473Plus.Exact.QuotientOrdered

namespace Q473Plus
open Module Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact

variable {p : ℕ} [Fact p.Prime] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable def smithReduction (b : Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ) :
    (N → ℤ_[p]) →+ (∀ i, ZMod (p ^ e i)) where
  toFun x i := PadicInt.toZModPow (e i) (b.equivFun x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem smith_kernel (b : Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ) :
    (smithReduction b e).ker =
      (Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i)).toAddSubgroup := by
  ext x
  have test (y : N → ℤ_[p]) : y ∈ (smithReduction b e).ker ↔
      ∀ i, (p : ℤ_[p]) ^ e i ∣ b.equivFun y i := by
    rw [AddMonoidHom.mem_ker,funext_iff]
    apply forall_congr'
    intro i
    change PadicInt.toZModPow (e i) (b.equivFun y i) = 0 ↔ _
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  rw [test]
  constructor
  · intro h
    choose a ha using h
    rw [← b.sum_equivFun x]
    apply Submodule.sum_mem
    intro i _
    rw [ha,mul_comm,mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · intro hx
    change x ∈ Submodule.span ℤ_[p] _ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      intro i
      by_cases h : j = i
      · subst i; simp
      · simp [h,Ne.symm h]
    | zero => simp
    | add y z _ _ hy hz => intro i; simpa using dvd_add (hy i) (hz i)
    | smul c y _ hy => intro i; simpa using dvd_mul_of_dvd_right (hy i) c

end Q473Plus
