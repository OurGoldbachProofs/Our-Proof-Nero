import Q484.Readout.RowOrbit
import Q484.Readout.RowSeriesCost
import Q484.Readout.RowChartCost
import Q484.Readout.IntegralSeriesLetter
import Q484.Readout.DyadicFixed
import Q484.Readout.OrbitPolynomial
import Q484.Readout.ChartExpansion
import Q484.Readout.ChartLetterCost
import Q484.Readout.IntegralSeries
import Q484.Readout.ChartSeriesBound

namespace Q484.Readout
open Q484.Arch Q484.Smooth MvPolynomial
open scoped NumberField

def jetPresentation {σ F X Y : Type} [Field F] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (p : Equiv.Perm X)
    (i : F) (bits D : ℕ) (rad : X → (F →+* ℂ) → ℝ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ) (U : Matrix Y Y F) : Prop :=
  ∃ (a : X → (Fin d → ℕ) → F) (q : MvPolynomial σ F),
    U = shiftedJet S e p a ∧ q.totalDegree ≤ D ∧
    (∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i) ∧
    ∀ x (ψ : F →+* ℂ) (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => ψ (a x k) * (rad x ψ : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (chart x ψ v) (MvPolynomial.map ψ q))
set_option maxHeartbeats 1600000 in
theorem rowOrbitLetter {σ F X Y : Type} [Fintype σ] [Field F] [NumberField F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W η K r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (e : Y ≃ X × ↥S) (p : Equiv.Perm X) (bad : Finset X)
    (good : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      eval (z x v) P = (f x v * h x v ^ M - u x v) / h x v ^ M ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z)))
    (I H : X → Ideal (𝓞 F)) (rad height : X → (F →+* ℂ) → ℝ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ x j, IntegralSeries (fun t : RowTests F d => t.1)
      (fun t l => (rad x t.1 : ℂ) * t.2.val l) (I x) (H x) J 1 (fun t => chart x t.1 t.2.val j))
    (hheight : ∀ x ψ, 1 ≤ height x ψ) (hrad : ∀ x ψ, 0 < rad x ψ) (hrad1 : ∀ x ψ, rad x ψ ≤ 1)
    (hbound : ∀ x ψ v, (∀ l, ‖v l‖ = 1) → ∀ u, ‖chart x ψ v u‖ ≤ height x ψ)
    (hm : ∀ x ∉ bad, rad x ρ = r)
    (hc : ∀ x ∉ bad, ∀ v, (∀ l, ‖v l‖ = 1) → chart x ρ v = z x v) :
    ∃ U : Matrix Y Y F,
      jetPresentation S e p i bits D rad chart U ∧
      (∀ y x, let t := p.symm (e y).1
              IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} *
                ((I t)^D * (H t)^J * factorialIdeal J)) (U y x)) ∧
      (∀ (ψ : F →+* ℂ) y x, let t := p.symm (e y).1
                            ‖ψ (U y x)‖ ≤ (((D : ℝ) + 1) ^ Fintype.card σ *
                              (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * (height t ψ ^ D / rad t ψ ^ J)) ∧
      ∀ (ψ : F →+* ℂ) (Φ : Equiv.Perm X), ψ i = ρ i →
        (∀ x, rad x ψ = rad (Φ x) ρ) →
        (∀ x v, (∀ i, ‖v i‖ = 1) → chart x ψ v = chart (Φ x) ρ v) →
        ∃ L E : Matrix Y Y ℂ, U.map ψ = shiftedJet S e p (fun x => b (Φ x)) + L + E ∧
          L.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε / r ^ J := by
  obtain ⟨G,hG,hden,hsize⟩ := rowSeriesCost I H J rad height chart hz hheight hrad hrad1 hbound
  let a := fun x (q : MvPolynomial σ F) k => ∑ j ∈ q.support, q.coeff j * G x j k
  have ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)) := by
    intro x hx q v hv
    simpa only [a, hm x hx, hc x hx v hv] using hG x q ρ v hv
  obtain ⟨q,hq,den,mass,L,E,hL,hl,hE,_⟩ := chart_letter ρ i hi P Z M bits D J hd hB hW hP hZ
    S hj hη hr hr' hε z f h u e p bad good a b hp ha hb
  let t := fun y => p.symm (e y).1
  have hsub (k l : ↥S) : (∑ i, (k.val - l.val) i) ≤ J :=
    le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) (hj k.val k.property)
  have hh (y : Y) (ψ : F →+* ℂ) : 0 ≤ height (t y) ψ ^ D / rad (t y) ψ ^ J :=
    div_nonneg (pow_nonneg (le_trans zero_le_one (hheight _ _)) _) (pow_nonneg (hrad _ _).le _)
  have hcst := shiftedJet_rowChartCost S e p G ρ i hi bits q den _ hh mass
    (fun y => (I (t y))^D * (H (t y))^J * factorialIdeal J)
    (fun j hj' y l _ => (hden (t y) j _ (hsub (e y).2 l)).restrict (Ideal.mul_mono
      (Ideal.mul_mono (Ideal.pow_le_pow_right ((le_totalDegree hj').trans hq))
        (Ideal.pow_le_pow_right (hsub (e y).2 l))) (factorialIdeal_anti (hsub (e y).2 l))))
    (fun ψ j hj' y l _ => hsize (t y) ψ D j ((le_totalDegree hj').trans hq) _ (hsub (e y).2 l))
  refine ⟨shiftedJet S e p (fun x => a x q),⟨(fun x => a x q),q,rfl,hq,den,fun x => hG x q⟩,hcst.1,hcst.2,?_⟩
  intro ψ Φ hψ he hv
  exact rowOrbit S e Φ p ρ ψ rad hrad he chart G hG q (dyadicFixed ψ ρ hψ den)
    hv _ rfl b L E hL hl hE

end Q484.Readout


