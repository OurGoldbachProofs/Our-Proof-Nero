import Q484.TraceNext.Envelope
import Q484.TraceNext.Chain
import Q484.TraceNext.StationEntry
import Q484.TraceNext.RankWidth
import Q484.TraceNext.LocalLetters

namespace Q484.TraceNext
open Q484.Compression Q484.Smooth Q484.Tensor Q484.ExtensionsFull Q484.TraceFull
open Q484.General Q484.Spectral Q484.Criterion
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {H m N s U k : ℕ}

/-- A finite chain in the original basis, together with its local main
letters.  Norm errors are controlled before any rank estimate is used. -/
structure LocalChain (H m N s U k : ℕ) (B Y R W δ : ℝ)
    (sample : SliceArray H m N s ℂ) where
  L : Type
  X : Type
  Core : Type
  A : Type
  Rep : Type
  [fx : Fintype X]
  [dx : DecidableEq X]
  [fh : Fintype Core]
  [dh : DecidableEq Core]
  [fa : Fintype A]
  [da : DecidableEq A]
  [fr : Fintype Rep]
  [dr : DecidableEq Rep]
  Z : L → Matrix X X ℂ
  main : L → Matrix X X ℂ
  terms : Fin (m*s) × Bool → List (ℂ × List L)
  corr : Fin (m*s) × Bool → Matrix X X ℂ
  out : Matrix (sliceEndpoint H m N s) X ℂ
  input : Matrix X (sliceEndpoint H m N s) ℂ
  read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input
  i : Matrix ((Core × A) × Rep) X ℂ
  p : Matrix X ((Core × A) × Rep) ℂ
  hip : p * i = 1
  M : L → A → Matrix Core Core ℂ
  fee : ℕ
  err : ℕ
  hX : (Fintype.card X:ℝ) ≤ B
  ht : ∀ t, ((terms t).length:ℝ) ≤ 3 * R
  hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ k
  hw : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ B
  hc : ∀ t x y, ‖corr t x y‖ ≤ B
  ho : ∀ x y, ‖out x y‖ ≤ B
  hi : ∀ x y, ‖input x y‖ ≤ B
  hp : ∀ x y, ‖p x y‖ ≤ Y
  hin : ∀ x y, ‖i x y‖ ≤ Y
  hZ : ∀ l x y, ‖Z l x y‖ ≤ B-δ
  split : ∀ l, ∃ L' E : Matrix X X ℂ, Z l = main l + L' + E ∧ L'.rank ≤ err ∧
    (∀ a b, ‖main l a b‖ ≤ Y) ∧ ∀ a b, ‖E a b‖ ≤ δ
  hM : ∀ l, (i * main l * p - repeatedBlock Rep (Matrix.blockDiagonal (M l))).rank ≤ fee
  hcore : ∀ t a x y, ‖station (fun l => M l a) (terms t) x y‖ ≤ Y
  hextra : ((Fintype.card ((Core × A) × Rep) - Fintype.card X : ℕ):ℝ) * R^3 ≤
    Fintype.card ((Core × A) × Rep)
  hfee : ((err+fee:ℕ):ℝ) * R^3 ≤ Fintype.card ((Core × A) × Rep)
  hcorr : ∀ t, 2 * ((corr t).rank : ℝ) * W ≤ Fintype.card ((Core × A) × Rep)

variable {B Y R W δ : ℝ} {sample : SliceArray H m N s ℂ}

theorem rectangular (D : LocalChain H m N s U k B Y R W δ sample)
    (hB : 2 ≤ B) (hδ : 0 ≤ δ) (hn : m*s ≤ U) (hk : k ≤ U) (hu : (U:ℝ)+1 ≤ B)
    (ha : (Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s):ℝ) ≤ B)
    (hr : 1 ≤ R) (hrB : 3 * R ≤ B) (hkr : (k:ℝ) ≤ R)
    (hw : 0 < W) (hwR : 12 * W ≤ R)
    (loss tolerance : ℝ) (hl : B^((2*k+7)*(U+3)) ≤ (2:ℝ)^loss)
    (hy : B^((2*k+7)*(U+3)) ≤ Y) (htol : δ * (2:ℝ)^loss ≤ tolerance) :
    letI := D.fx
    letI := D.dx
    letI := D.fh
    letI := D.dh
    letI := D.fa
    letI := D.da
    letI := D.fr
    letI := D.dr
    let width := ⌊(Fintype.card ((D.Core × D.A) × D.Rep) : ℝ) / W⌋₊
    ∃ V : D.L → Matrix D.X D.X ℂ,
      (Real.sqrt (∑ a, ‖slice (fun t => station D.Z (D.terms t) + D.corr t) word D.out D.input a -
        slice (fun t => station V (D.terms t) + D.corr t) word D.out D.input a‖^2) ≤ tolerance) ∧
      RawModel (Fin (Fintype.card D.Core)) (Fin (Fintype.card D.Rep)) H m N s (Fintype.card D.A)
        width (Y^10) 0 (sliceMatrix (fun t => station V (D.terms t) + D.corr t) word D.out D.input) ∧
      RawModel (Fin (Fintype.card D.Core)) (Fin (Fintype.card D.Rep)) H m N s (Fintype.card D.A)
        width (Y^10) tolerance sample := by
  letI := D.fx
  letI := D.dx
  letI := D.fh
  letI := D.dh
  letI := D.fa
  letI := D.da
  letI := D.fr
  letI := D.dr
  dsimp only
  let width := ⌊(Fintype.card ((D.Core × D.A) × D.Rep) : ℝ) / W⌋₊
  obtain ⟨V,h,hv,_⟩ := localLetters D.Z D.main D.i D.p
    (fun l => repeatedBlock D.Rep (Matrix.blockDiagonal (D.M l)))
    (B-δ) δ Y D.err D.fee D.hZ D.split D.hM
  rw [sub_add_cancel] at h
  have ht := fun t => (D.ht t).trans hrB
  have e := (weightedError D.Z V D.terms D.corr D.out D.input B δ loss hB hδ D.hX hn hk hu ha ht
    D.hlen D.hw h D.hc D.ho D.hi hl).trans htol
  have h1 : 1 ≤ B := by linarith
  have hY : B^(2*k+4) ≤ Y := (pow_le_pow_right₀ h1
    (by nlinarith : 2*k+4 ≤ (2*k+7)*(U+3))).trans hy
  have hb : B ≤ Y := (le_self_pow₀ h1 (by omega : 2*k+4 ≠ 0)).trans hY
  have hv' := fun t x y => (stationBound V (D.terms t) (D.corr t) B k hB D.hX (ht t)
    (D.hlen t) (D.hw t) (fun l i j => (h l i j).2.1) (D.hc t) x y).trans hY
  have hwidth := station_rank_width D.i D.p V D.M D.terms D.corr R W hr hw hwR D.ht
    (fun t w hmem => (Nat.cast_le.mpr (D.hlen t w hmem)).trans hkr) D.hextra
    (fun l => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv l))
      (pow_nonneg (zero_le_one.trans hr) 3)).trans D.hfee) D.hcorr
  have run := chainRaw V D.terms D.corr D.out D.input D.i D.p D.hip D.M Y width (hB.trans hb)
    (D.hX.trans hb) hv' (fun x y => (D.ho x y).trans hb) (fun x y => (D.hi x y).trans hb)
    D.hp D.hin D.hcore hwidth
  refine ⟨V,e,run _ 0 (by intro a b; simp),run _ _ ?_⟩
  intro a b
  have hread : sample a b =
      sliceMatrix (fun t => station D.Z (D.terms t) + D.corr t) word D.out D.input a b :=
    congrArg (fun T : SliceArray H m N s ℂ => T a b) D.read
  rw [hread]
  exact entryTransfer (fun t => station D.Z (D.terms t) + D.corr t)
    (fun t => station V (D.terms t) + D.corr t) D.out D.input e a b

#print axioms rectangular
end Q484.TraceNext
