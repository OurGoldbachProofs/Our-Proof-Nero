import Q484.General.ResolvedPadding
import Q484.General.WeightedRegisterFiber
import Q484.General.ParameterGrid
namespace Q484.General
open Q484.Upper MvPolynomial
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem resolved_fiber {ι L K X σ κ W V : Type} [Field L] [Field K] [NumberField L] [NumberField K]
    [Algebra L K] [Algebra L ℂ] {size d : ℕ} [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] {c₀ : (K →ₐ[L] ℂ) → ℕ}
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k k₃ m J N s n₀ : ℕ} {d₀ : (K →ₐ[L] ℂ) → ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (Z : ((Fin s × Bool) × ι) × ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K)
    (weight : ((Fin s × Bool) × ((Fin k → ℤ) ⊕ Finset (Fin k))) → ι → MvPolynomial V K) (S : Finset ι)
    (letters : ((Fin s × Bool) × ((Fin k → ℤ) ⊕ Finset (Fin k))) → Matrix X X (MvPolynomial V K))
    (hletters : letters = fun l => ∑ j ∈ S, weight l j • (Z ((l.1,j),l.2)).map C)
    {U r₁ r dim total : ℕ} {x bound B₁ b₁ α : ℝ}
    (hr : 0 < r) (hbound : 0 ≤ bound) (hB : 0 ≤ B₁)
    (R T : ℝ) (hR : 0 < R)
    {μ : ℝ} (hmass : 0 ≤ μ) (hb₁ : 0 ≤ b₁) (hα : 0 ≤ α)
    (hd : ∀ l j, j ∈ S → (weight l j).totalDegree ≤ d)
    (hm : ∀ (φ : K →ₐ[L] ℂ) l,
      (∑ j ∈ S, ∑ e ∈ (weight l j).support, ‖φ ((weight l j).coeff e)‖) ≤ μ)
    (hsel : total = dim * full.card) (hU : 2 ≤ U) (hn : k*(3*2^k) ≤ U)
    (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hfactor : ∀ φ, c₀ φ * (d₀ φ * N^n₀) = N^dim) :
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k₃ → Fin N))
    let V₀ := U*((waveIndices x).card+1)
    let a := uniformActive (N^total) r V₀
    let fee := ⌊(Fintype.card X : ℝ) / R^3⌋₊
    r * V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^U →
    r₁ ≤ Fintype.card X/(2*U^500) →
    (((waveIndices x).card*(k*(3*2^k))*S.card*(8*U^500) : ℕ):ℝ) ≤ R^3 →
    (∀ φ : K →ₐ[L] ℂ,
      ∃ u : BoxInputs (((Fin s × Bool) × ι) × ((Fin k → ℤ) ⊕ Finset (Fin k))) X
          (Fin (c₀ φ)) κ W k₃ m J (d₀ φ) N full q,
        u.bound ≤ bound ∧ (∀ j a i l, ‖u.M j a i l‖ ≤ B₁) ∧
        (∀ j, u.cost j ≤ fee) ∧
        2*Real.exp T*(V₀:ℝ)^1000 ≤ Fintype.card (↥full → Fin (tileRows (d₀ φ) (∏ i,q i))) ∧
        (∏ i,q i)*full.card*2*V₀^1000 ≤ d₀ φ ∧
        ∀ t l, boundedLetter m l →
          ∃ P E : Matrix X X ℂ, (Z (t,l)).map φ.toRingHom = u.U₀ (t,l) + P + E ∧
            P.rank ≤ fee ∧ (∀ a b, ‖u.U₀ (t,l) a b‖ ≤ b₁) ∧ ∀ a b, ‖E a b‖ ≤ α) →
    ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m) (fun l => (letters l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom (fun t l => (t,l)) Y (Fin a) (Fin r) U r₁ x bound
        (μ * (max 1 (size : ℝ))^d * B₁) (μ * (max 1 (size : ℝ))^d * b₁)
        (μ * (max 1 (size : ℝ))^d * α) := by
  subst letters
  intro Y V₀ a fee hs hx hsize hr₁ hscale hres node φ
  obtain ⟨u,hb,hM,hc,hi,htile,hsplit⟩ := hres φ
  have pad := resolved_padding (X:=X) (Y:=Y) full q x R T S.card (hfactor φ) hsel
    hU hr hn hR hrT htile hs hi hx hsize hr₁ hscale
  have hw := parameter_weight_grid φ.toRingHom S weight node hd (hm φ)
  have herr : (fee:ℝ)*R^3 ≤ Fintype.card X :=
    (le_div_iff₀ (by positivity : 0<R^3)).mp (Nat.floor_le (by positivity))
  exact weighted_register_fiber (U:=U) (r₁:=r₁) (x:=x) (a:=a)
    (registerBox u) Z φ.toRingHom (fun t l => (t,l)) (fun l j => ((l.1,j),l.2)) weight S
    hr hbound hB hb hM (fun i => ((node i).val : K)) fee R hR herr
    (mul_nonneg hmass (by positivity : 0 ≤ (max 1 (size : ℝ))^d))
    hb₁ hα hw (fun t l hl p _ => hsplit (t,p) l hl) hc pad.1 pad.2.1 pad.2.2
end Q484.General
