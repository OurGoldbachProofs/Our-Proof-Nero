import Q484.Smooth.SampledPhysicalFamily
namespace Q484.JointCrystal
open Q484.Smooth Q484.Compression Q484.Readout Q484.Stopping
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem curve_window_physical_letters {H n N s k m J : ℕ} [NeZero N] {σ η K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
    [Field K] (S : AddSubgroup (η → ZMod N)) [Fintype S] (h : η → ℂ) (hs : sampledBounds h m k N S)
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × (Multiplicative S)))
    (key : Fin n ↪ (Fin k → κ))
    (coord : Fin n ↪ ↥full × η)
    (rest : W → (Fin k → κ) → (↥full → (Multiplicative S)) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →+* ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (window : Fin (n*s) × Bool → ℤ → Prop) (ρ ε : ℝ)
    (hm : 0 < m) (hu : ∀ t u, window t u → u.natAbs < m^k)
    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤ ε) :
    let A := jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode h) m)
    let bound := Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card (↥full)
    let v := fun (r : ↥full) (g : Multiplicative S) (p : Fin n) =>
      if (coord p).1 = r then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (r : ↥full) (p : Fin n) => if (coord p).1 = r then h (coord p).2 else 0
    let X := (RetainedBox full m J × (↥full → (Multiplicative S))) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    let loss := fun u : ℤ =>
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × (Multiplicative S)) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            k * (3 * 2^k) * r * N
    (∀ t u, window t u → (loss u : ℝ) ≤ ρ * N) →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t u, boundedLetter m (.inl u) → ∃ L E : Matrix I I ℂ,
      (Z (encode t (.inl u))).map τ = P t (.inl u) + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    (∀ t a, boundedLetter m (.inr a) → ∃ d : ℕ, 0 < d ∧
      d * ((Z (encode t (.inr a))).map τ - P t (.inr a)).rank ≤ d * r) →
    ∃ D : Matrix (↥full → Multiplicative (η → ZMod N)) (↥full → Fin m × Multiplicative S) ℂ,
      D * A = 1 ∧ A * D = 1 ∧ (∀ y i, ‖A y i‖ ≤ bound) ∧ (∀ i y, ‖D i y‖ ≤ bound) ∧
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ, ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm (jointFrequency coord) A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ ε) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m d).map (encode t)) := by
  intro A bound v H₀ X e₀ C R q P loss hR hp hshift hphase
  refine sampledPhysicalFamily W S h hs full idx e key coord rest b U V huv hvu τ r B δ
    hB hδ Z encode window ρ ε hm hu hε hR hp ?_
  intro t l hl
  cases l with
  | inl u => exact hshift t u hl
  | inr a =>
    obtain ⟨d,hd,hr⟩ := hphase t a hl
    refine ⟨(Z (encode t (.inr a))).map τ - P t (.inr a), 0, ?_,
      Nat.le_of_mul_le_mul_left hr hd, ?_⟩
    · change _ = P t (.inr a) + _ + 0
      abel
    · intro i j
      simpa using hδ

end Q484.JointCrystal
