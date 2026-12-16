import Q484.Signed.LocalAdditive
import Q484.Signed.SigmaInverse

namespace Q484.Signed
open Filter Topology PowerSeries

variable {K : Type*} [NontriviallyNormedField K]

theorem sigma_local_additive {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {P : K → A} {Q : K → B} {g : K → K} {f : A →+ B}
    (hp : ∀ᶠ z : K × K in 𝓝 0, P (z.1 + z.2) = P z.1 + P z.2)
    (hq : ∀ᶠ z : K × K in 𝓝 0, Q (z.1 + z.2) = Q z.1 + Q z.2)
    (hi : ∃ s ∈ 𝓝 (0 : K), Set.InjOn Q s)
    (hf : ∀ᶠ x in 𝓝 0, Q (g x) = f (P x))
    (hg : Tendsto g (𝓝 0) (𝓝 0)) :
    ∀ᶠ z : K × K in 𝓝 0, g (z.1 + z.2) = g z.1 + g z.2 := by
  obtain ⟨s,hs,hi⟩ := hi
  have h₁ : Tendsto (fun z : K × K => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun z : K × K => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have h₃ : Tendsto (fun z : K × K => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa using h₁.add h₂
  have hu : Tendsto (fun z : K × K => (g z.1, g z.2)) (𝓝 0) (𝓝 0) :=
    (hg.comp h₁).prodMk_nhds (hg.comp h₂)
  filter_upwards [hp, hu.eventually hq, h₁.eventually hf, h₂.eventually hf,
    h₃.eventually hf, (hg.comp h₃) hs, (h₃.comp hu) hs] with z hP hQ hx hy hz ha hb
  refine hi ha hb ?_
  change Q (g (z.1 + z.2)) = Q (g z.1 + g z.2)
  change Q (g z.1 + g z.2) = Q (g z.1) + Q (g z.2) at hQ
  exact hz.trans ((congrArg f hP).trans ((map_add f _ _).trans
    ((congrArg₂ (· + ·) hx.symm hy.symm).trans hQ.symm)))

variable [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K]
    {E E' : WeierstrassCurve K} {v w : PowerSeries K}

private def sigmaLocalCoordinate : E.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -x / y

theorem SigmaFormalChart.local_injective (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (d : SigmaFormalChart E v) (P : K → E.toAffine.Point) (h0 : P 0 = 0)
    (hp : ∀ᶠ x in 𝓝 0, x ≠ 0 → d.atPoint x (P x)) :
    ∃ s ∈ 𝓝 (0 : K), Set.InjOn P s := by
  obtain ⟨_,_,hz,_,_,_,_,_,r,hr,hi⟩ := d.inverse p
  have he : ∀ᶠ x in 𝓝 0, sigmaLocalCoordinate (E := E) (P x) = d.parameter x := by
    filter_upwards [hp] with x hx
    by_cases h : x = 0
    · rw [h,h0,hz]
      rfl
    obtain ⟨a,b,ha,_,hb,_,he⟩ := hx h
    rw [he, parameter, ha.1.tsum_eq]
    change -(a/b) / (-1/b) = a
    field_simp
  refine ⟨_, inter_mem (Metric.ball_mem_nhds _ hr) he, ?_⟩
  intro x hx y hy hxy
  exact hi hx.1 hy.1 (hx.2.symm.trans ((congrArg (sigmaLocalCoordinate (E := E)) hxy).trans hy.2))

theorem sigma_hmap_of_local_group (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {d : SigmaFormalChart E v} {e : SigmaFormalChart E' w}
    {P : K → E.toAffine.Point} {Q : K → E'.toAffine.Point}
    {f : E.toAffine.Point →+ E'.toAffine.Point} {g : K → K} {l : K}
    (hp : ∀ᶠ z : K × K in 𝓝 0, P (z.1 + z.2) = P z.1 + P z.2)
    (hq : ∀ᶠ z : K × K in 𝓝 0, Q (z.1 + z.2) = Q z.1 + Q z.2)
    (hP : ∀ᶠ x in 𝓝 0, x ≠ 0 → d.atPoint x (P x))
    (hQ : ∀ᶠ x in 𝓝 0, x ≠ 0 → e.atPoint x (Q x)) (h0 : Q 0 = 0)
    (hf : ∀ᶠ x in 𝓝 0, Q (g x) = f (P x))
    (hg : g 0 = 0) (hd : HasDerivAt g l 0) (hl : l ≠ 0) :
    ∀ᶠ x in 𝓝 0, x ≠ 0 → ∀ R, d.atPoint x R → e.atPoint (l * x) (f R) := by
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg] using hd.continuousAt.tendsto
  have ha := sigma_local_additive hp hq (e.local_injective p Q h0 hQ) hf ht
  filter_upwards [local_additive_linear p hd ha, hP, ht.eventually hQ, hf] with x hx h₁ h₂ he
  intro hn R hr
  rw [← SigmaFormalChart.atPoint_unique (h₁ hn) hr, ← he, ← hx]
  exact h₂ (hx.symm ▸ mul_ne_zero hl hn)

end Q484.Signed
