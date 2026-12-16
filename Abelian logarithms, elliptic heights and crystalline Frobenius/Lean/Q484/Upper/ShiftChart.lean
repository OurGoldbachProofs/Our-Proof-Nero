import Q484.Smooth.OrbitRegister
namespace Q484.Upper
open Q484.Smooth Q484.Readout Q484.Arch
open scoped Classical

variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {k N : ℕ} [NeZero N]

structure ShiftChart (τ : K →+* ℂ) (Z : Matrix X X K)
    (C : Matrix X (Y × (Fin k → Fin N)) ℂ) (u : Fin k → ℤ)
    (r : ℕ) (ε : ℝ) where
  T : Type
  [finT : Fintype T]
  [decT : DecidableEq T]
  d : ℕ
  S : Finset (Fin d → ℕ)
  hS : ∀ a ∈ S, ∀ b, b ≤ a → b ∈ S
  e : X ≃ T × ↥S
  p : Equiv.Perm T
  φ : T → (Fin k → ℤ) →+ ℂ
  z : T → (Fin k → ℤ) →+ (Fin d → ℂ)
  c : T → Y → ℂ
  φ₀ : T → Y → ℂ
  z₀ : T → Y → Fin d → ℂ
  θ : T → ℂ
  w : T → Fin d → ℂ
  hφ : ∀ t, φ (p t) = φ t
  hz : ∀ t, z (p t) = z t
  hc : ∀ t y, c (p t) y = c t y
  hθ : ∀ t y, φ₀ (p t) y - φ₀ t y = θ t
  hw : ∀ t y, z₀ (p t) y - z₀ t y = w t
  column : C = stationColumn e
      (fun t (y : Y × (Fin k → Fin N)) =>
        c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
      (fun t y => z₀ t y.1 + z t (registerLift y))
  bad : Finset T
  cost : bad.card * S.card + Fintype.card Y * (crossingRows N (-u)).card ≤ r
  selective :
    let b := stationJetCoeff
      (fun t => Complex.exp (θ t + φ t (-u))) (fun t => w t + z t (-u))
    ∃ L E : Matrix X X ℂ, Z.map τ = shiftedJet S e p b + L + E ∧
      L.rank ≤ bad.card * S.card ∧ ∀ i j, ‖E i j‖ ≤ ε

theorem ShiftChart.approx {τ : K →+* ℂ} {Z : Matrix X X K}
    {C : Matrix X (Y × (Fin k → Fin N)) ℂ} {u : Fin k → ℤ}
    {r : ℕ} {ε B : ℝ} (h : ShiftChart τ Z C u r ε)
    (D : Matrix (Y × (Fin k → Fin N)) X ℂ) (hcd : C * D = 1)
    (hp : ∀ i j, ‖(C * blockShiftLetter N Y u * D) i j‖ ≤ B) :
    ∃ L E : Matrix X X ℂ, Z.map τ = C * blockShiftLetter N Y u * D + L + E ∧
      L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  letI := h.finT
  letI := h.decT
  rw [h.column] at hcd hp ⊢
  obtain ⟨L,E,he,hr,_,hε⟩ := orbitRegister u h.S h.hS h.e h.p h.φ h.z h.c h.φ₀ h.z₀
    h.θ h.w h.hφ h.hz h.hc h.hθ h.hw Z τ (h.bad.card * h.S.card) D hcd hp h.selective
  exact ⟨L,E,he,hr.trans h.cost,hε⟩

end Q484.Upper
