import Q484.Signed.SigmaBernardiResult

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

local instance bernardiNZPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)]

variable {W p K F E'} (D : SigmaBernardiData W p K F E')
    (g : Kˣ →* Multiplicative K) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)

namespace SigmaBernardiResult
variable {D g h1' h3'} (R : SigmaBernardiResult D g h1' h3')

private theorem chart_nonzero {P : PowerSeries K} (t : SigmaFormalChart E' P)
    {z : K} {A : E'.toAffine.Point} (h : t.atPoint z A) : z ≠ 0 := by
  obtain ⟨a,b,_,hb,nb,_⟩ := h
  intro hz
  subst z
  have e := hb.1.unique (hasSum_single 0 (f := fun n : ℕ => coeff n t.w * (0 : K)^n)
    (by intro n hn; rw [zero_pow hn,mul_zero]))
  exact nb (by simpa only [pow_zero,mul_one,coeff_zero_eq_constantCoeff,t.zero_w] using e)

set_option maxHeartbeats 2500000 in
theorem arg_ne (B : (W.map (Int.castRingHom ℚ)).Point) (d : F) (hg : R.good B d) :
    (R.l : K) * R.q B ≠ 0 :=
  chart_nonzero (Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec) hg.1

set_option maxHeartbeats 2500000 in
theorem den_ne (B : (W.map (Int.castRingHom ℚ)).Point) (d : F) (hg : R.good B d) :
    (d : K) ≠ 0 := by
  have he : ‖(d : K)‖ = ‖(R.l : K) * R.q B‖ := hg.2.1
  rw [← norm_ne_zero_iff, he]
  exact norm_ne_zero_iff.mpr (R.arg_ne B d hg)

set_option maxHeartbeats 4500000 in
theorem uniform_nonzero :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m →
      ∀ (B : (W.map (Int.castRingHom ℚ)).Point) (d : F), R.good (m • B) d →
        (d : K) ≠ 0 ∧ bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
          ((R.l : K) * R.q (m • B)) ≠ 0 := by
  letI := D.topology.top p
  letI := D.topology.compact p
  letI := D.topology.sep p
  letI := D.topology.disconnected p
  let t := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  let z := fun A : bernardiFibre W p => (R.l : K) * algebraMap ℚ_[p.val] K (R.L A)
  have cont : Continuous z :=
    continuous_const.mul ((continuous_algebraMap ℚ_[p.val] K).comp R.continuous)
  have hz : Tendsto z (𝓝 0) (𝓝 0) := by
    simpa only [show z 0 = 0 by simp [z]] using (cont.tendsto 0)
  have near : ∀ᶠ A in 𝓝 (0 : bernardiFibre W p), z A ≠ 0 →
      bernardiSum (sigma_formal_chart_exists E' h1' h3').choose (z A) ≠ 0 :=
    (hz.eventually (bernardi_disc_values p.val t h1' h3')).mono fun _ h hn => (h hn).1
  obtain ⟨U,hu,sub⟩ := bernardi_shrink (V := {A : bernardiFibre W p | z A ≠ 0 →
    bernardiSum (sigma_formal_chart_exists E' h1' h3').choose (z A) ≠ 0}) near
  let V : OpenAddSubgroup (bernardiFibre W p) := ⟨U,hu⟩
  obtain ⟨n,hn,mem⟩ := common_compact_multiple (A := fun _ : Unit => bernardiFibre W p) (fun _ => V)
  refine ⟨n,hn,?_⟩
  rintro m ⟨k,rfl⟩ B d hg
  refine ⟨R.den_ne _ d hg, ?_⟩
  have hmem : bernardiActualPoint W p.val ((n*k) • B) ∈ U := by
    rw [mul_smul,map_nsmul]
    exact mem () (bernardiActualPoint W p.val (k • B))
  have he : z (bernardiActualPoint W p.val ((n*k) • B)) ≠ 0 →
      bernardiSum (sigma_formal_chart_exists E' h1' h3').choose
        (z (bernardiActualPoint W p.val ((n*k) • B))) ≠ 0 := sub hmem
  exact he (R.arg_ne _ d hg)

end SigmaBernardiResult
end
end Q484.Signed


