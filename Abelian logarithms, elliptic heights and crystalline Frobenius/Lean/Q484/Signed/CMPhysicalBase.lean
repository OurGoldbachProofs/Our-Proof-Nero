import Q484.Signed.CMBaseFrame
import Q484.Signed.CMBaseFinite

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Mixed PowerSeries

variable {I K : Type} [NontriviallyNormedField K] [CharZero K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (F : Subfield K) [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

theorem cm_finite_number_base (T : Set F) (ht : T.Finite) :
    ∃ B : IntermediateField ℚ K, NumberField B ∧ ∀ z ∈ T, (z : K) ∈ B := by
  classical
  have fin := ht.image (algebraMap F K)
  let B := IntermediateField.adjoin ℚ (↑fin.toFinset : Set K)
  haveI : FiniteDimensional ℚ B := by
    apply IntermediateField.finiteDimensional_adjoin
    intro a ha
    have hm : a ∈ (algebraMap F K) '' T := by simpa using ha
    obtain ⟨z,_,rfl⟩ := hm
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).isIntegral.algebraMap
  refine ⟨B,by constructor <;> infer_instance,?_⟩
  intro z hz
  change algebraMap F K z ∈ B
  apply IntermediateField.subset_adjoin
  exact fin.mem_toFinset.mpr (Set.mem_image_of_mem _ hz)

variable [IsUltrametricDist K] [CompleteSpace K] [LinearOrder I] [Finite I]

set_option maxHeartbeats 3200000 in
theorem cm_physical_base (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    {E : WeierstrassCurve K} {v : PowerSeries K} (chart : SigmaFormalChart E v)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h2 : E.a₂ ∈ F) (h4 : E.a₄ ∈ F) (h6 : E.a₆ ∈ F)
    (m : ℕ) (q : I → ℚ_[p]) (l s d : I → F) (D : PairIndex I → F)
    (extra : Set F) (hextra : extra.Finite) :
    let Q := fun i => (m : K) * ((l i : K) * algebraMap ℚ_[p] K (q i))
    let x := cmReceivingFrame g (bernardiSum v) Q (cmZeta E v ∘ Q)
      (fun i => (s i : K)) (fun i => (d i : K)) (fun e => (D e : K)) (E.a₂ / 3)
    ∃ B : IntermediateField ℚ K, ∃ _ : NumberField B,
      E.a₁ ∈ B ∧ E.a₂ ∈ B ∧ E.a₃ ∈ B ∧ E.a₄ ∈ B ∧ E.a₆ ∈ B ∧
      (∀ i, (l i : K) ∈ B) ∧ (∀ i, (s i : K) ∈ B) ∧ (∀ i, (d i : K) ∈ B) ∧
      (∀ e, (D e : K) ∈ B) ∧ (∀ z ∈ extra, (z : K) ∈ B) ∧
      ∀ i, x i ∈ cmBaseClosure p B.val := by
  classical
  intro Q x
  let T := ({⟨E.a₂,h2⟩,⟨E.a₄,h4⟩,⟨E.a₆,h6⟩} : Set F) ∪ Set.range l ∪ Set.range s ∪
    Set.range d ∪ Set.range D ∪ extra
  have ht : T.Finite := by
    have h : ({⟨E.a₂,h2⟩,⟨E.a₄,h4⟩,⟨E.a₆,h6⟩} : Set F).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact ((((h.union (Set.finite_range l)).union (Set.finite_range s)).union
      (Set.finite_range d)).union (Set.finite_range D)).union hextra
  obtain ⟨B,hB,inc⟩ := cm_finite_number_base F T ht
  have b2 : E.a₂ ∈ B := inc ⟨E.a₂,h2⟩ (by simp [T])
  have b4 : E.a₄ ∈ B := inc ⟨E.a₄,h4⟩ (by simp [T])
  have b6 : E.a₆ ∈ B := inc ⟨E.a₆,h6⟩ (by simp [T])
  have bl (i) := inc (l i) (by simp [T])
  have bs (i) := inc (s i) (by simp [T])
  have bd (i) := inc (d i) (by simp [T])
  have bD (e) := inc (D e) (by simp [T])
  refine ⟨B,hB,h1.symm ▸ B.zero_mem,b2,h3.symm ▸ B.zero_mem,b4,b6,bl,bs,bd,bD,
    fun z hz => inc z (Or.inr hz),?_⟩
  let M := cmBaseClosure p B.val
  letI : FiniteDimensional ℚ_[p] M := cmBaseClosure_finite p B.val
  have sub {a : K} (ha : a ∈ B) : a ∈ M := (cmBasePoint p B.val ⟨a,ha⟩).property
  have qm (i) : Q i ∈ M :=
    M.mul_mem (M.natCast_mem m) (M.mul_mem (sub (bl i)) (M.algebraMap_mem _))
  exact cm_receiving_mem g (bernardiSum v) Q (cmZeta E v ∘ Q)
    (fun i => (s i : K)) (fun i => (d i : K)) (fun e => (D e : K))
    (E.a₂ / 3) M.toSubfield (cm_log_field p g hg M)
    (fun _ hz => (cm_sum_field M chart (sub b2) (sub b4) (sub b6) hz).1) qm
    (fun i => (cm_sum_field M chart (sub b2) (sub b4) (sub b6) (qm i)).2.2)
    (fun i => sub (bs i)) (fun i => sub (bd i)) (fun e => sub (bD e))
    (M.div_mem (sub b2) (by simpa using M.natCast_mem 3))

end Q484.Signed
