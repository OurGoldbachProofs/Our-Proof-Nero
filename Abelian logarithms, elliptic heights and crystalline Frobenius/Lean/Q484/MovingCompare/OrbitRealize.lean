import Q484.MovingCompare.OrbitLetterMargin
import Q484.MovingCompare.OrbitLetters
import Q484.MovingCompare.OrbitNetworkLoss
import Q484.MovingCompare.OrbitBlockLoss
import Q484.MovingCompare.OrbitFactorLoss
namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]


variable {Ξ : Type}

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

theorem OrbitLetters.realize (v : OrbitLetters τ g x Z digits)
    {bits r k d u cap : ℕ} {W B₀ T R₀ precision height : ℝ}
    (hW : 1 ≤ W) (hu : 1 ≤ (u:ℝ)) (hn : m*s+1 ≤ u)
    (hprec : 200*(u:ℝ)*W ≤ precision) (hle : precision ≤ height) (hk : height ≤ (k:ℝ))
    (hB₀ : 1 ≤ B₀) (hB : B₀ ≤ 2^W) (hT : T ≤ 2^W) (hR : R₀ ≤ 2^W)
    (hdim : (Fintype.card X:ℝ) ≤ 2^W)
    (hentry : (Fintype.card (Entry (m*s) d):ℝ) ≤ 2^W)
    (hwave : ((waveIndices x).card:ℝ) ≤ 2^W)
    (hh : (Fintype.card v.H:ℝ) ≤ 2^W)
    (hb : (Fintype.card (RoundState (Fintype.card v.A) v.I v.H):ℝ) ≤ 2^W)
    (hU₀ : 0 ≤ v.U) (hU : v.U ≤ 2^(height/3))
    (hV₀ : 0 ≤ v.V) (hV : v.V ≤ 2^(height/3))
    (hM₀ : 0 ≤ v.matrixSize) (hM : v.matrixSize ≤ 2^W)
    (hsize : v.digitSize ≤ 2^W) (herr : v.digitError ≤ 2^(-(7/4:ℝ)*precision))
    (hlen : ∀ t z, (digits t z).length ≤ u)
    (hrank : ∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ cap) :
    ∃ w : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d,
      Fintype.card w.A = Fintype.card v.A ∧ Fintype.card w.I = Fintype.card v.I ∧
      Fintype.card w.H = Fintype.card v.H ∧ w.q = cap ∧ w.w = cap := by
  have hp0 : 0 ≤ precision := le_trans (by positivity) hprec
  obtain ⟨α,B,δ,he,hcore,hnorm,hα,hsmall,hd,hδ⟩ :=
    orbit_letter_margin hW hu hdim v.hDigit hsize v.hError herr (by linarith only [hprec,hp0])
  have hd' : δ ≤ 1 := hδ.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -precision-precision/2 ≤ 0 by linarith))
  obtain ⟨P,R,C,loss,hp,hc,hend,hP,hR',hw,hcost,hloss,hR₀,hR₁⟩ :=
    orbit_network_loss (bits := bits) hW (show 1 ≤ u by exact_mod_cast hu) hn hd hd' hB hT hR hdim hentry hwave
  obtain ⟨bs,bc,E,hbs,hblock,hbc,hbc₀,hE,hE₀,hE₁⟩ :=
    orbit_block_loss bits hW hu (by positivity) (by positivity) hM₀ hh hwave hM
  obtain ⟨hpos,hleft,hright,hmain,hfull,hfactor⟩ :=
    orbit_factor_loss hW hu hR₀ hR₁ hdim hb hU₀ hU hV₀ hV hE₀ hE₁ (hprec.trans hle) hk
  have hδloss : δ * (2:ℝ)^loss ≤ (2:ℝ)^(-precision) := by
    refine (mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ (2:ℝ)^loss)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hloss,hprec])
  have hl (t z) : ((digits t z).length:ℝ) ≤ u := by exact_mod_cast hlen t z
  let w : ShiftWord τ g x Z digits bits r B₀ T R₀ precision k d :=
    { v with
      q := cap
      w := cap
      B := B
      α := α
      δ := δ
      R := R
      P := P
      C := C
      loss := loss
      E := E
      hEndpoint := hend
      blockSize := bs
      blockCost := bc
      hSize := hbs
      hBlock := fun t z _ => hblock _ (hl t z)
      hBlockCost := hbc
      hNonneg := hbc₀
      hE := hE
      hmodel := fun t z _ => (hrank t z).1
      he := fun t z _ => he _ (hl t z)
      hcore := fun t z _ => hcore _ (hl t z)
      hgrid := fun t z _ => (hrank t z).2
      hnorm := hnorm
      hα := hα
      hB := hB₀.trans (le_add_of_nonneg_right hd)
      hd := hd
      hp := hp
      hc := hc
      small := hsmall
      hP := hP
      hR := hR'
      hw := hw
      hcost := hcost
      hprec := hδloss
      pos := hpos
      hLeft := hleft
      hRight := hright
      hMain := hmain
      hFull := hfull
      hFactor := hfactor }
  exact ⟨w,rfl,rfl,rfl,rfl,rfl⟩

end
end Q484.MovingCompare

