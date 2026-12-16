import Q473Plus.Effect.SectionClearing
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {n d k : ℕ}

theorem finite_product_mem (V : Submodule K S) {α : Type} (s : Finset α)
    (f : α → S) (hf : ∀ i, f i ∈ V) : (∏ i ∈ s, f i) ∈ V^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨1,map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (hf i) ih

theorem clear_on_charts (x : Fin n → S) (V Y : Submodule K S)
    (basis : V = Submodule.span K (Set.range x))
    (charts : ∀ i, ∀ y ∈ Y, y*x i^k ∈ V^(d+k)) :
    Y * V^(n*k+1) ≤ V^(d+(n*k+1)) := by
  classical
  have pw : V^(n*k+1) = Submodule.span K
      (Set.range (fun w : Fin (n*k+1) → Fin n => ∏ i, x (w i))) := by
    rw [basis,Submodule.span_pow,word_range]
  rw [pw]
  apply Submodule.mul_le.mpr
  intro y hy z hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | mem z hz =>
    obtain ⟨w,rfl⟩ := hz
    obtain ⟨i,hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card w (n := k) (by simp)
    obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq hi.le
    have inc : s ⊆ Finset.univ := Finset.subset_univ _
    have first : (∏ j ∈ s, x (w j)) = x i^k := by
      rw [Finset.prod_eq_pow_card (b := x i) (fun j hj => congrArg x (Finset.mem_filter.mp (sub hj)).2),size]
    have rest := finite_product_mem V (Finset.univ \ s) (fun j => x (w j))
      (fun j => by rw [basis]; exact Submodule.subset_span ⟨w j,rfl⟩)
    have total := Submodule.mul_mem_mul (charts i y hy) rest
    rw [← pow_add,Finset.card_sdiff_of_subset inc] at total
    change y * (∏ j, x (w j)) ∈ V^(d+(n*k+1))
    rw [← Finset.prod_sdiff inc, mul_comm (∏ j ∈ Finset.univ \ s, x (w j)),first,← mul_assoc]
    have bound := Finset.card_le_card inc
    rw [Finset.card_univ,Fintype.card_fin] at bound
    rw [Finset.card_univ,Fintype.card_fin,show d+k+(n*k+1-s.card)=d+(n*k+1) by omega] at total
    exact total
end Q473Plus.Effect
