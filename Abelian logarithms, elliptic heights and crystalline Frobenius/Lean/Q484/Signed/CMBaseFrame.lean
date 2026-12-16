import Q484.Signed.CMBaseClosure
import Q484.Signed.CMReceivingField

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Mixed Q484.Division NumberField IsDedekindDomain PowerSeries

variable {I K Base : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K] [LinearOrder I] [Field Base] [NumberField Base]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : Base →ₐ[ℚ] K)

theorem cm_base_frame [FiniteDimensional ℚ_[p] (cmBaseClosure p σ)]
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    {E : WeierstrassCurve K} {v : PowerSeries K} (chart : SigmaFormalChart E v)
    (q : I → ℚ_[p]) (l s d : I → Base) (D : PairIndex I → Base)
    (h₂ : E.a₂ ∈ Set.range σ) (h₄ : E.a₄ ∈ Set.range σ) (h₆ : E.a₆ ∈ Set.range σ)
    (F : Type) [Field F] [NumberField F] [Algebra Base F] [FiniteDimensional Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hw : ∀ a ∈ place, ‖σ (a : Base)‖ < 1) :
    let Q := fun i => σ (l i) * algebraMap ℚ_[p] K (q i)
    let x := cmReceivingFrame g (bernardiSum v) Q (cmZeta E v ∘ Q) (σ ∘ s) (σ ∘ d)
      (σ ∘ D) (E.a₂ / 3)
    ∃ emb : ∀ w, ↥(cmMarkField x) →ₐ[ℚ] receiveField F p place w,
      (∀ w, Isometry (emb w)) ∧ ∀ w j, ‖emb w (cmMarkLift x j)‖ = ‖x j‖ := by
  intro Q x
  let M := cmBaseClosure p σ
  have sub : Set.range σ ⊆ (M : Set K) := subset_closure
  have am (a : Base) : σ a ∈ M := sub (Set.mem_range_self a)
  have qm (i : I) : Q i ∈ M := M.mul_mem (am _) (M.algebraMap_mem _)
  have h2 := sub h₂
  have h4 := sub h₄
  have h6 := sub h₆
  have hx : ∀ i, x i ∈ M :=
    cm_receiving_mem g (bernardiSum v) Q (cmZeta E v ∘ Q) (σ ∘ s) (σ ∘ d)
      (σ ∘ D) (E.a₂ / 3) M.toSubfield (cm_log_field p g hg M)
      (fun _ hz => (cm_sum_field M chart h2 h4 h6 hz).1) qm
      (fun i => (cm_sum_field M chart h2 h4 h6 (qm i)).2.2)
      (fun i => am (s i)) (fun i => am (d i)) (fun e => am (D e))
      (M.div_mem h2 (by simpa using M.natCast_mem 3))
  obtain ⟨emb,iso,_⟩ := cm_base_receive p σ F place hw
  exact ⟨cmMarkReceive x M hx F place emb,
    fun w => cmMarkReceive_isometry x M hx F place emb w iso,
    fun w => cmMarkReceive_lift_norm x M hx F place emb w iso⟩

end Q484.Signed
