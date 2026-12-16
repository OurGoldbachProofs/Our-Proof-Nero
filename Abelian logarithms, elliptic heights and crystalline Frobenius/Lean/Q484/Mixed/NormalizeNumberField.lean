import Q484.Mixed.AlgebraicNorm
import Q484.Mixed.IntegralNormalize
import Q484.Mixed.NormScale

namespace Q484.Mixed

variable {K F T : Type} [Field K] [NumberField K]
  [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F] [ProperSpace F] [Fintype T]

theorem normalize_number_field {p : ℕ} (hp : p.Prime) (hsmall : ‖(p : F)‖ < 1)
    (embed : K →+* F) (logp : Kˣ →* Multiplicative F)
    (u : Kˣ) (hu : (u : K) = p) (hlog : logp u = 1) (a : T → Kˣ)
    (tors powers : Subgroup Kˣ) (hmem : u ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℕ, 0 < e ∧ ∃ v : T → ℤ, (∀ i, u ^ v i ∈ powers) ∧
    (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ tors ⊔ powers → m = 0) ∧
    ∃ k : ℕ, 0 < k ∧ d ∣ k ∧ ∀ i,
      ‖embed ((a i ^ e / u ^ v i : Kˣ) : K) ^ k - 1‖ < ε ∧
      logp ((a i ^ e / u ^ v i) ^ k) = (logp (a i)) ^ (e * k) := by
  have ha (i : T) : IsAlgebraic ℚ (embed (a i : K)) := by
    change IsAlgebraic ℚ (embed.toRatAlgHom (a i : K))
    rw [← mem_algebraicClosure_iff, map_mem_algebraicClosure_iff, mem_algebraicClosure_iff]
    exact Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨e, he, v, hv⟩ := common_norm_scale (fun i => ‖embed (a i : K)‖) ‖(p : F)‖
    (fun i => algebraic_norm_power hp hsmall
      ((map_ne_zero_iff embed embed.injective).mpr (a i).ne_zero) (ha i))
  refine ⟨e, he, v, integral_normalization embed logp u hlog a e he v ?_
    tors powers hmem hind d hd ε hε⟩
  intro i
  rw [hu, map_natCast]
  exact hv i

end Q484.Mixed

