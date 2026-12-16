import Q484.Signed.CMReceivingMem
import Q484.Signed.CMSumField
import Q484.Signed.CMLogField

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Mixed PowerSeries
noncomputable section
variable {I K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [CompleteSpace K] [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

def cmZeta (E : WeierstrassCurve K) (v : PowerSeries K) (z : K) : K :=
  (∑' n : ℕ, coeff n (derivative (bernardiSeries v)) * z^n) / bernardiSum v z -
    (E.a₂ / 3)*z

theorem cm_receiving_field (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    {E : WeierstrassCurve K} {v : PowerSeries K} (chart : SigmaFormalChart E v)
    (q s d : I → K) (D : PairIndex I → K)
    (hq : ∀ i, q i ∈ algebraicClosure ℚ_[p] K)
    (hs : ∀ i, s i ∈ algebraicClosure ℚ_[p] K)
    (hd : ∀ i, d i ∈ algebraicClosure ℚ_[p] K)
    (hD : ∀ e, D e ∈ algebraicClosure ℚ_[p] K)
    (h₂ : E.a₂ ∈ algebraicClosure ℚ_[p] K) (h₄ : E.a₄ ∈ algebraicClosure ℚ_[p] K)
    (h₆ : E.a₆ ∈ algebraicClosure ℚ_[p] K) :
    ∃ M : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] M ∧
      ∀ i, cmReceivingFrame g (bernardiSum v) q (cmZeta E v ∘ q) s d D (E.a₂ / 3) i ∈ M := by
  classical
  let T := ({E.a₂,E.a₄,E.a₆} : Set K) ∪ Set.range q ∪ Set.range s ∪ Set.range d ∪ Set.range D
  have fin : T.Finite := by
    unfold T
    have h : ({E.a₂,E.a₄,E.a₆} : Set K).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact (((h.union (Set.finite_range q)).union (Set.finite_range s)).union
      (Set.finite_range d)).union (Set.finite_range D)
  let M := IntermediateField.adjoin ℚ_[p] (↑fin.toFinset : Set K)
  have incl : T ⊆ (M : Set K) := fun _ h =>
    IntermediateField.subset_adjoin _ _ (by simpa using h)
  haveI : FiniteDimensional ℚ_[p] M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    have mem : z ∈ T := by simpa using hz
    apply IsAlgebraic.isIntegral
    apply mem_algebraicClosure_iff.mp
    simp only [T,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range] at mem
    rcases mem with (((((rfl|rfl|rfl)|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact h₂
    · exact h₄
    · exact h₆
    · exact hq i
    · exact hs i
    · exact hd i
    · exact hD i
  have h2 : E.a₂ ∈ M := incl (by simp [T])
  have h4 : E.a₄ ∈ M := incl (by simp [T])
  have h6 : E.a₆ ∈ M := incl (by simp [T])
  have qm (i : I) : q i ∈ M := incl (by simp [T])
  refine ⟨M,inferInstance,cm_receiving_mem g (bernardiSum v) q (cmZeta E v ∘ q) s d D
    (E.a₂ / 3) M.toSubfield (cm_log_field p g hg M) ?_ qm ?_ ?_ ?_ ?_ ?_⟩
  · exact fun _ hx => (cm_sum_field M chart h2 h4 h6 hx).1
  · exact fun i => (cm_sum_field M chart h2 h4 h6 (qm i)).2.2
  · exact fun i => incl (by simp [T])
  · exact fun i => incl (by simp [T])
  · exact fun i => incl (by simp [T])
  · exact M.div_mem h2 (by simpa using M.natCast_mem 3)

end
end Q484.Signed

