import Q484.Upper.OrbitFiber
import Q484.Tensor.Rank

namespace Q484.ExtensionsFull
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

theorem rebalance {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ}
    {Z : Ξ → Matrix X X K} {ψ : K →+* ℂ}
    {encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ}
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    {U r₁ : ℕ} {x bound B₁ b₁ α b : ℝ}
    (fiber : OrbitFiber (m₂ := m₂) Z ψ encode Y A I U r₁ x bound B₁ b₁ α)
    (hz : ∀ t l, boundedLetter m₂ l → ∀ i j, ‖((Z (encode t l)).map ψ) i j‖ ≤ b) :
    OrbitFiber (m₂ := m₂) Z ψ encode Y A I U r₁ x bound B₁ (b + α) α := by
  obtain ⟨V,M,c,r,e,f,hV,⟨i,p,hpi,hi,hp,hc⟩,hM,hr,hs,hw⟩ := fiber
  have existsV (j : Ξ) : ∃ D : Matrix X X ℂ, (D - V j).rank ≤ r j ∧
      ∀ t l, boundedLetter m₂ l → encode t l = j →
        ∃ E : Matrix X X ℂ, (Z j).map ψ = D + E ∧
          (∀ a b' , ‖D a b'‖ ≤ b + α) ∧ ∀ a b', ‖E a b'‖ ≤ α := by
    by_cases had : ∃ t l, boundedLetter m₂ l ∧ encode t l = j
    · obtain ⟨t,l,hl,rfl⟩ := had
      obtain ⟨L,E,hEq,hL,_,hE⟩ := hV t l hl
      refine ⟨V (encode t l) + L,by simpa using hL,fun _ _ _ _ => ⟨E,hEq,?_,hE⟩⟩
      rw [eq_sub_of_add_eq hEq.symm]
      intro a b'
      exact (norm_sub_le _ _).trans (add_le_add (hz t l hl a b') (hE a b'))
    · exact ⟨V j,by simp,fun t l hl he => (had ⟨t,l,hl,he⟩).elim⟩
  choose D hD hd using existsV
  refine ⟨D,M,fun j => r j + c j,fun _ => 0,0,e+f,?_,⟨i,p,hpi,hi,hp,?_⟩,hM,?_,
    by simpa using hs,by simpa using hw⟩
  · intro t l hl
    obtain ⟨E,hEq,hb,hE⟩ := hd _ t l hl rfl
    exact ⟨0,E,by simpa using hEq,by simp,hb,hE⟩
  · intro w
    have hword : ((w.map D).prod - (w.map V).prod).rank ≤ (w.map r).sum := by
      have hh := wordCorrectionRank (w.map fun j => (D j,V j))
      simp only [List.map_map, Function.comp_def] at hh
      refine hh.trans ?_
      clear hh
      induction w with
      | nil => simp
      | cons j w ih => exact Nat.add_le_add (hD j) ih
    have hsand := (Matrix.rank_mul_le_left (i * ((w.map D).prod - (w.map V).prod)) p).trans
      ((Matrix.rank_mul_le_right i _).trans hword)
    rw [Matrix.mul_sub,Matrix.sub_mul] at hsand
    have hsum : (w.map fun j => r j + c j).sum = (w.map r).sum + (w.map c).sum := by
      clear hword hsand
      induction w with
      | nil => simp
      | cons j w ih => simp only [List.map_cons,List.sum_cons,ih]; omega
    rw [hsum,← sub_add_sub_cancel (i * (w.map D).prod * p) (i * (w.map V).prod * p)]
    exact (rankSumBound _ _).trans ((Nat.add_le_add hsand (hc w)).trans (by omega))
  · intro t l hl
    exact ⟨le_rfl,Nat.add_le_add (hr t l hl).1 (hr t l hl).2⟩

#print axioms rebalance
end Q484.ExtensionsFull

