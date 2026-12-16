import Q484.OneEquation.GroundReceiver

namespace Q484.QuantTheta
open Q484.Signed Q484.Mixed Q484.Division Q484.CompareFull Q484.Upper
open NumberField IsDedekindDomain
noncomputable section
set_option maxHeartbeats 2200000

variable {L C ι : Type} [Field L] [NumberField L] [NontriviallyNormedField C]
    [CharZero C] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] C]
    [CompleteSpace C] [IsAlgClosed C] [IsUltrametricDist C]
    (σ : L →ₐ[ℚ] C) (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] (hw : ∀ a ∈ v₀, ‖σ (a : L)‖ < 1)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (x₀ : ι → C) (mem : ∀ i, x₀ i ∈ closure (Set.range σ))

include hw mem

/-- Use the inverse of the chosen completion equivalence at each place.
It recovers the entire marked tuple and the prescribed embedding on the base. -/
theorem movingLifts :
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (Kv v)
    ∃ (point : ∀ v, ι → Kv v) (lift : ∀ v, Kv v →+* C),
      (∀ v x, ‖lift v x‖ = ‖x‖) ∧ (∀ v i, lift v (point v i) = x₀ i) ∧
      ∀ v a, lift v (embed v (algebraMap L K a)) = σ a := by
  intro Kv embed
  letI := σ.toRingHom.toAlgebra
  have one (v : ↥(primesOverFinset v₀ (𝓞 K))) :
      ∃ (y : ι → Kv v) (f : Kv v →+* C), (∀ x, ‖f x‖ = ‖x‖) ∧
        (∀ i, f (y i) = x₀ i) ∧ ∀ a, f (embed v (algebraMap L K a)) = σ a := by
    obtain ⟨τ,e,j,he,_,_,hj,hbase⟩ := cm_base_receive_with_extension p σ K v₀ hw v
    let f := (closureField τ).val.toRingHom.comp e.symm.toRingHom
    have h (z : cmBaseClosure p σ) : f (e (j z)) = z.val := by
      change (e.symm (e (j z))).val = _
      rw [e.symm_apply_apply]
      exact hj z
    refine ⟨fun i => e (j ⟨x₀ i,mem i⟩), f, ?_, fun i => h ⟨x₀ i,mem i⟩, ?_⟩
    · intro x
      change ‖e.symm x‖ = ‖x‖
      have hx := he.dist_eq (e.symm x) 0
      rw [e.apply_symm_apply, map_zero, dist_zero_right, dist_zero_right] at hx
      exact hx.symm
    · intro a
      change f (algebraMap K (receiveField K p v₀ v) (algebraMap L K a)) = _
      rw [← hbase]
      exact h (cmBasePoint p σ a)
  choose point lift h using one
  exact ⟨point,lift,fun v => (h v).1,fun v => (h v).2.1,fun v => (h v).2.2⟩

theorem movingReceiver :
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (Kv v)
    let prime := vPrime (F := K) (NeZero.ne v₀)
    places.Nonempty ∧ (∀ v ∈ places, v.IsMaximal) ∧
    (∀ v, DenseRange (embed v)) ∧ (∀ v, (prime v).asIdeal = v.val) ∧
    (∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation K x ≤ 1) ∧
    (∀ v ∈ places, v ≠ ⊥) ∧ (∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)})) ∧
    (∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹) ∧
    (∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1) ∧
    (∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1) ∧
    (1 / (Module.finrank ℚ L : ℝ) ≤ ∑ v ∈ places,
      (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ)) ∧
    ∃ (point : ∀ v, ι → Kv v) (lift : ∀ v, Kv v →+* C),
      (∀ v x, ‖lift v x‖ = ‖x‖) ∧ (∀ v i, lift v (point v i) = x₀ i) ∧
      ∀ v a, lift v (embed v (algebraMap L K a)) = σ a := by
  intro places Kv embed prime
  obtain ⟨hne,hs,hn0,hover,hweight⟩ := receivePlaces K p v₀
  exact ⟨hne,hs,receive_dense K p v₀,fun _ => rfl,receive_compatible K p v₀,
    hn0,hover,receive_norm K p v₀,
    fun v z => (receive_localRing K p v₀ v _).mpr (nodeRing_mem K v.val z),
    receive_unit K p v₀,hweight,movingLifts p σ v₀ hw K x₀ mem⟩

/-- Restrict the same completion data to any prescribed collection of places
over the marked base prime. The weight for a subset is handled separately. -/
theorem movingLiftsOn (places : Finset (Ideal (𝓞 K)))
    (hsub : places ⊆ primesOverFinset v₀ (𝓞 K)) :
    let inc := fun v : ↥places => (⟨v.val,hsub v.property⟩ : ↥(primesOverFinset v₀ (𝓞 K)))
    let Kv := fun v => receiveField K p v₀ (inc v)
    let embed := fun v => algebraMap K (Kv v)
    (∀ v, DenseRange (embed v)) ∧
    (∀ v x, ‖embed v x‖ ≤ 1 → (vPrime (NeZero.ne v₀) (inc v)).valuation K x ≤ 1) ∧
    (∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹) ∧
    (∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1) ∧
    (∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1) ∧
    ∃ (point : ∀ v, ι → Kv v) (lift : ∀ v, Kv v →+* C),
      (∀ v x, ‖lift v x‖ = ‖x‖) ∧ (∀ v i, lift v (point v i) = x₀ i) ∧
      ∀ v a, lift v (embed v (algebraMap L K a)) = σ a := by
  intro inc Kv embed
  obtain ⟨_,_,hd,_,hc,_,_,hn,hi,hu,_,point,lift,isom,hp,hbase⟩ :=
    movingReceiver p σ v₀ hw K x₀ mem
  exact ⟨fun v => hd (inc v),fun v => hc (inc v),fun v => hn (inc v),
    fun v => hi (inc v),fun v => hu (inc v),fun v => point (inc v),
    fun v => lift (inc v),fun v => isom (inc v),fun v => hp (inc v),fun v => hbase (inc v)⟩
end
end Q484.QuantTheta

