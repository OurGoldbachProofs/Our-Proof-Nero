import Q484.MovingCompare.JetDigits
import Q484.MovingCompare.ChainLabels
import Q484.MovingCompare.CostShift

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem singletonCosts {L : Type} (ts : List (ℂ × List L))
    (h : ∀ c ∈ ts, c.2.length = 1) (extra : ℕ) (f : L → ℕ)
    (n : ℕ) (hf : ∀ l, f l ≤ n) :
    (ts.map fun c => if c.2.isEmpty then extra else 0).sum +
      (ts.map fun c => (c.2.map f).sum).sum ≤ ts.length * n := by
  induction ts with
  | nil => simp
  | cons c ts ih =>
    have h₁ := h c (by simp)
    have h₂ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨l,hl⟩ := List.length_eq_one_iff.mp h₁
    simp only [List.map_cons, List.sum_cons, hl, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, zero_add, List.map_nil, List.sum_nil, add_zero, List.length_cons, Nat.succ_mul]
    have := hf l
    omega

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s d k : ℕ}
    {X A I H : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Nonempty I]

abbrev ShiftLetter (m s : ℕ) (x : ℝ) := (Fin (m*s) × Bool) × ↥(waveIndices x)

def jetShift (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (x : ℝ) (Z : Fin (m*s) × Bool → ℤ → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    (terms : Fin (m*s) × Bool → List (K × List (ShiftLetter m s x)))
    (corr : Fin (m*s) × Bool → Matrix X X K)
    (out : Matrix (ChainEnd (m*s) d) X K) (input : Matrix X (ChainEnd (m*s) d) K)
    (hlen : ∀ a, (terms a).length = (waveIndices x).card ∧ ∀ c ∈ terms a, c.2.length = 1)
    {r bits : ℕ} {B₀ B α δ R P C T loss precision U V E : ℝ}
    (hms : 0 < m*s)
    (hr : ∀ a (σ : K →+* ℂ), ((corr a).map σ).rank ≤ r)
    (hall : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ (σ : K →+* ℂ) j k, ‖σ (Z t z j k)‖ ≤ B₀)
    (hT : ∀ a (σ : K →+* ℂ) j k, ‖σ (corr a j k)‖ ≤ T)
    (ho : ∀ σ : K →+* ℂ, ∀ j k, ‖σ (out j k)‖ ≤ R)
    (hi : ∀ σ : K →+* ℂ, ∀ j k, ‖σ (input j k)‖ ≤ R)
    (hs : ∀ (σ : K →+* ℂ) (n : ℕ) (b : ℝ), 0 ≤ b → ∀ a,
      stationCost n b ((terms a).map fun c => (σ c.1, c.2)) ≤
        ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) * ((n : ℝ) * 2 * b)))
    (core model : Fin (m*s) × Bool → ℤ → Matrix X X ℂ)
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (hip : p * i = 1)
    (M : Fin (m*s) × Bool → ℤ → A → Matrix H H ℂ)
    {q w : ℕ}
    (hmodel : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (model t z - core t z).rank ≤ q)
    (he : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ j l, ‖model t z j l - orbitEmbedding τ g (Z t z j l)‖ ≤ α)
    (hcore : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ j l, ‖core t z j l‖ + α ≤ B)
    (hgrid : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (i * core t z * p - repeatedBlock I (Matrix.blockDiagonal (M t z))).rank ≤ w)
    (hnorm : 1 ≤ B) (hα : 0 ≤ α) (hB : 1 ≤ B₀ + δ) (hd : 0 ≤ δ)
    (hp : 0 ≤ P) (hc : 0 ≤ C)
    (small : (Fintype.card X : ℝ) * 2 * B * α ≤ δ)
    (hP : ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits) *
      ((Fintype.card X : ℝ) * 2 * (B₀ + δ))) ≤ P)
    (hR : P * (B₀ + δ) + T ≤ R)
    (hw : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      (m*s+1 : ℕ) * R^(m*s)) * P ≤ C)
    (hcost : (Fintype.card (Entry (m*s) d) : ℝ) * C ≤ (2 : ℝ)^loss)
    (hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision))
    (hU : ∀ x y, ‖i x y‖ ≤ U) (hV : ∀ x y, ‖p x y‖ ≤ V)
    (bound :
      let σ := (orbitEmbedding τ g).toRingHom
      let coeff := fun a => (terms a).map fun c => (σ c.1,c.2)
      let main := fun z => repeatedBlock I (Matrix.blockDiagonal
        (fun a => station (fun l : ShiftLetter m s x => M l.1 (u l.1 l.2) a) (coeff z)))
      ∀ a j l, ‖main a j l‖ ≤ E)
    (pos : 0 ≤ (Fintype.card X : ℝ)^2 * U * R * V + E)
    (hLeft : (Fintype.card X : ℝ) * (R * V) ≤ 2^k)
    (hRight : (Fintype.card X : ℝ) * (U * R) ≤ 2^k)
    (hMain : E ≤ 2^k)
    (hFull : E + ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k)
    (hFactor : (Fintype.card (RoundState (Fintype.card A) I H) : ℝ) *
      ((Fintype.card X : ℝ)^2 * U * R * V + E) ≤ 2^k) :
    JetDigits τ g (fieldArray (fun l : ShiftLetter m s x => Z l.1 (u l.1 l.2))
      terms corr (word ∘ reverseBitsEquiv (m*s)) out input) precision k where
  A := A
  I := I
  H := H
  L := ShiftLetter m s x
  S := Fin (m*s) × Bool
  X := X
  ρ := r + (waveIndices x).card * (q + w)
  D := ShiftLetter m s x
  Z := fun l => Z l.1 (u l.1 l.2)
  digit := fun l => [l]
  core := fun l => core l.1 (u l.1 l.2)
  error := fun l => model l.1 (u l.1 l.2) - core l.1 (u l.1 l.2)
  ε := fun l => (Z l.1 (u l.1 l.2)).map (orbitEmbedding τ g) - model l.1 (u l.1 l.2)
  B := B
  α := α
  hnorm := hnorm
  hα := hα
  terms := terms
  corr := corr
  word := word ∘ reverseBitsEquiv (m*s)
  out := out
  input := input
  actual := by simp
  cost := fun _ => w
  B₀ := B₀
  δ := δ
  R := R
  P := P
  C := C
  T := T
  loss := loss
  hB := hB
  hd := hd
  hp := hp
  hc := hc
  small := by intro l; simpa using small
  split := by
    intro l a _
    have ha := hu a.1 a.2 a.2.property
    refine ⟨by abel, ?_⟩
    intro j t
    have h₁ := hcore _ _ ha j t
    have h₂ := he _ _ ha j t
    rw [norm_sub_rev] at h₂
    simp only [Matrix.sub_apply, Matrix.map_apply]
    exact ⟨(le_add_of_nonneg_right hα).trans h₁,
      (norm_add_le _ _).trans ((add_le_add le_rfl h₂).trans h₁), h₂⟩
  hb := by
    intro l j t
    simpa using hall _ _ (hu l.1 l.2 l.2.property) (orbitEmbedding τ g).toRingHom j t
  hT := fun a => hT a (orbitEmbedding τ g).toRingHom
  hR := hR
  ho := ho (orbitEmbedding τ g).toRingHom
  hi := hi (orbitEmbedding τ g).toRingHom
  hs := fun a => (hs (orbitEmbedding τ g).toRingHom _ _ (zero_le_one.trans hB) a).trans hP
  hw := by intro a; simpa [Function.comp_apply] using hw
  hcost := hcost
  hprec := hprec
  i := i
  p := p
  hip := hip
  M := fun l => M l.1 (u l.1 l.2)
  grid := fun l => hgrid _ _ (hu l.1 l.2 l.2.property)
  label := reverseLabel hms
  hword := reverseLabel_word hms
  bit := reverseLabel_bit hms
  U := U
  V := V
  E := E
  hU := hU
  hV := hV
  bound := by simpa using bound
  pos := pos
  rank := by
    let σ := (orbitEmbedding τ g).toRingHom
    intro _ _ a
    refine Nat.add_le_add (hr a σ) ?_
    let ts := (terms a).map fun c => (σ c.1, c.2)
    have ht : ∀ c ∈ ts, c.2.length = 1 := by
      intro c hc'
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc'
      exact (hlen a).2 b hb
    have h := singletonCosts ts ht (Fintype.card ((H × A) × I) - Fintype.card X)
      (fun l => (model l.1 (u l.1 l.2) - core l.1 (u l.1 l.2)).rank + w)
      (q+w) (fun l => Nat.add_le_add_right (hmodel _ _ (hu l.1 l.2 l.2.property)) _)
    have hts : ts.length = (waveIndices x).card := by simp [ts, (hlen a).1]
    rw [hts] at h
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, zero_add] using h
  hLeft := hLeft
  hRight := hRight
  hMain := hMain
  hFull := hFull
  hFactor := hFactor

end
end Q484.MovingCompare

