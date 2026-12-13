import GapsSieveTenEncode
open Finset
namespace Gaps.Sieve
theorem eraseD_weight_sum (D : Finset ℕ) (W X : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ d ∈ Fintype.piFinset (fun _ : ι => support W X),
      ∑ e ∈ Fintype.piFinset (fun _ : ι => support W X),
       if (fun i => eraseD D (d i)) = (fun i => eraseD D (e i))
       then ∏ i, ((eraseD D (d i)).totient : ℝ)⁻¹ else 0) ≤
       ((4:ℝ)^Fintype.card ι)^D.card * (mass W X)^Fintype.card ι := by
  classical
  let A := Fintype.piFinset (fun _ : ι => support W X)
  let trim := fun d : ι → ℕ => fun i => eraseD D (d i)
  let bits := fun d : ι → ℕ => fun p : ↥D => univ.filter fun i => p.val ∣ d i
  let good := (A ×ˢ A).filter fun x => trim x.1 = trim x.2
  let code := fun x : (ι → ℕ) × (ι → ℕ) =>
    (trim x.1,fun p : ↥D => (bits x.1 p,bits x.2 p))
  let wt := fun d : ι → ℕ => ∏ i, ((d i).totient:ℝ)⁻¹
  have inj : ∀ d ∈ A, ∀ e ∈ A, trim d = trim e → bits d = bits e → d = e := by
    intro d hd e he ht hb
    funext i
    refine eraseD_inj (Fintype.mem_piFinset.mp hd i) (Fintype.mem_piFinset.mp he i)
      (congrFun ht i) ?_
    intro p hp
    simpa [bits] using Finset.ext_iff.mp (congrFun hb ⟨p,hp⟩) i
  have ic : Set.InjOn code good := by
    intro x hx y hy eq
    obtain ⟨hx,hxe⟩ := mem_filter.mp hx
    obtain ⟨hy,hye⟩ := mem_filter.mp hy
    obtain ⟨ha,hb⟩ := Prod.mk.inj eq
    exact Prod.ext
      (inj _ (mem_product.mp hx).1 _ (mem_product.mp hy).1 ha
        (funext fun p => congrArg Prod.fst (congrFun hb p)))
      (inj _ (mem_product.mp hx).2 _ (mem_product.mp hy).2 (hxe.symm.trans (ha.trans hye))
        (funext fun p => congrArg Prod.snd (congrFun hb p)))
  have sub : good.image code ⊆ A ×ˢ univ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      eraseD_mem D (Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp hx).1).1 i),
      mem_univ _⟩
  calc
    _ = ∑ x ∈ good.image code, wt x.1 := by
      rw [sum_image ic]
      unfold good
      rw [sum_filter,sum_product]
    _ ≤ ∑ x ∈ A ×ˢ (univ : Finset (↥D → Finset ι × Finset ι)), wt x.1 := by
      exact sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
        prod_nonneg fun _ _ => by positivity)
    _ = _ := by
      rw [sum_product]
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      unfold A wt
      rw [sum_prod_piFinset (support W X) (fun (_ : ι) a => (a.totient:ℝ)⁻¹)]
      simp [mass,← mul_pow]
#print axioms eraseD_weight_sum
end Gaps.Sieve
