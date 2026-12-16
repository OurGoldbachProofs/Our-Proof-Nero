import Q484.Upper.FieldModel
import Q484.Smooth.WordLocal
import Q484.Smooth.WordSplit

namespace Q484.Tensor
open Q484.Upper Q484.Smooth Q484.Compression Q484.Quant Q484.Spectral

set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ} {L S X : Type}
    [Fintype X] [DecidableEq X]

noncomputable def orbitSelectionModel (τ : K →ₐ[ℚ] ℂ)
    (terms : S → List (K × List L)) (corr : S → Matrix X X K)
    (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (V : (K ≃ₐ[F] K) → L → Matrix X X ℂ) (g : K ≃ₐ[F] K) : Entry s d → ℂ :=
  let σ := (orbitEmbedding τ g).toRingHom
  orbitSlice (fun a => station (V g) ((terms a).map fun c => (σ c.1,c.2)) + (corr a).map σ)
    word (out.map σ) (input.map σ)

theorem orbitSelectionChain {H A I : Type} [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (τ : K →ₐ[ℚ] ℂ) (good : (K ≃ₐ[F] K) → Prop)
    (letters : L → Matrix X X K) (terms : S → List (K × List L))
    (corr : S → Matrix X X K) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (ideal : (K ≃ₐ[F] K) → L → Matrix X X ℂ) (ρ : (K ≃ₐ[F] K) → L → ℕ)
    (B₀ δ R P C T loss precision : ℝ)
    (hB : 1 ≤ B₀ + δ) (hd : 0 ≤ δ) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (sel : ∀ g, g ≠ 1 → good g → ∀ l, ∃ W : Matrix X X ℂ,
      (ideal g l - W).rank ≤ ρ g l ∧
      ∀ j k, ‖W j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ)
    (hb : ∀ (σ : K →+* ℂ) l j k, ‖σ (letters l j k)‖ ≤ B₀)
    (hT : ∀ (σ : K →+* ℂ) a j k, ‖σ (corr a j k)‖ ≤ T)
    (hR : P * (B₀ + δ) + T ≤ R)
    (ho : ∀ (σ : K →+* ℂ) a b, ‖σ (out a b)‖ ≤ R)
    (hi : ∀ (σ : K →+* ℂ) a b, ‖σ (input a b)‖ ≤ R)
    (hs : ∀ (σ : K →+* ℂ) a, stationCost (Fintype.card X) (B₀ + δ)
      ((terms a).map fun c => (σ c.1, c.2)) ≤ P)
    (hw : ∀ w, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)) :
    ∃ V : (K ≃ₐ[F] K) → L → Matrix X X ℂ,
      (∀ g, ¬ (g ≠ 1 ∧ good g) → ∀ l, V g l = (letters l).map (orbitEmbedding τ g)) ∧
      (∀ g, g ≠ 1 → good g → ∀ l, (ideal g l - V g l).rank ≤ ρ g l) ∧
      ∀
        (i : (K ≃ₐ[F] K) → Matrix ((H × A) × I) X ℂ)
        (p : (K ≃ₐ[F] K) → Matrix X ((H × A) × I) ℂ)
        (hip : ∀ g, g ≠ 1 → good g → p g * i g = 1)
        (M : (K ≃ₐ[F] K) → L → A → Matrix H H ℂ),
      ∀ g, g ≠ 1 → good g → Nonempty (ChainData τ g
        (fieldArray letters terms corr word out input)
        (orbitSelectionModel τ terms corr word out input V g) precision) := by
  classical
  let V := fun g l => if h : g ≠ 1 ∧ good g then (sel g h.1 h.2 l).choose
    else (letters l).map (orbitEmbedding τ g)
  have spec (g : K ≃ₐ[F] K) (hne : g ≠ 1) (hg : good g) (l : L) :
      (ideal g l - V g l).rank ≤ ρ g l ∧
      ∀ j k, ‖V g l j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ := by
    simp only [V, dite_eq_left (show g ≠ 1 ∧ good g from ⟨hne,hg⟩)]
    exact (sel g hne hg l).choose_spec
  refine ⟨V,fun g h l => by simp only [V, dite_eq_right h],
    fun g hne hg l => (spec g hne hg l).1,?_⟩
  intro i p hip M g hne hg
  let σ := (orbitEmbedding τ g).toRingHom
  refine ⟨fieldModel τ g letters terms corr word out input (V g) (i g) (p g) (hip g hne hg)
    (M g) (B₀+δ) R P C T δ 0 0 loss precision hB (by simpa using hd) hp hc ?_
    (hT σ) hR (ho σ) (hi σ) (hs σ) hw hcost (by simpa using hprec)⟩
  intro l j k
  have he := (spec g hne hg l).2 j k
  refine ⟨(hb σ l j k).trans (le_add_of_nonneg_right hd),?_,?_⟩
  · have hnorm : ‖V g l j k‖ ≤ ‖σ (letters l j k)‖ + ‖V g l j k - σ (letters l j k)‖ := by
      have ht := norm_add_le (σ (letters l j k)) (V g l j k - σ (letters l j k))
      rw [add_comm (σ (letters l j k)), sub_add_cancel] at ht
      exact ht
    exact hnorm.trans
      (add_le_add (hb σ l j k) he)
  · rw [norm_sub_rev]
    simpa using he

end

theorem orbitWordSelection {K I L : Type*} [Field K] [Fintype I] [DecidableEq I]
    (τ : K →+* ℂ) (Z : L → Matrix I I K) (P A ε : L → Matrix I I ℂ)
    (w : List L) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hs : ∀ l ∈ w, (Z l).map τ = P l + A l + ε l)
    (ha : ∀ l ∈ w, ∀ i j, ‖P l i j‖ ≤ B)
    (hb : ∀ l ∈ w, ∀ i j, ‖P l i j + ε l i j‖ ≤ B)
    (he : ∀ l ∈ w, ∀ i j, ‖ε l i j‖ ≤ δ) :
    ∃ M : Matrix I I ℂ,
      ((w.map P).prod - M).rank ≤ (w.map fun l => (A l).rank).sum ∧
      ∀ i j, ‖M i j - τ ((w.map Z).prod i j)‖ ≤
        (Fintype.card I : ℝ)^w.length * (w.length + 1 : ℕ) * B^w.length * δ := by
  obtain ⟨M,hr,hm⟩ := wordSplit τ (fun l : {l // l ∈ w} => Z l.val)
    (fun l => P l.val) (fun l => A l.val) (fun l => ε l.val) w.attach B δ hB hδ
    (fun l => hs l.val l.property) (fun l => ha l.val l.property)
    (fun l => hb l.val l.property) (fun l => he l.val l.property)
  have hneg (X : Matrix I I ℂ) : (-X).rank ≤ X.rank := by
    simpa only [neg_mul, Matrix.one_mul] using Matrix.rank_mul_le_right (-1 : Matrix I I ℂ) X
  refine ⟨M,?_,?_⟩
  · simpa using (hneg _).trans hr
  · intro i j
    rw [norm_sub_rev]
    simpa using hm i j

theorem digitSelectionBounds {K X : Type*} [Field K] [NumberField K]
    [Fintype X] [DecidableEq X] {m k N : ℕ} [NeZero N]
    (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m)
    (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K)
    (τ : K →+* ℂ) (ideal : Matrix X X ℂ)
    (J : Ideal (NumberField.RingOfIntegers K)) (B ε δ : ℝ) (r ρ : ℕ)
    (hz : ∀ l, boundedLetter m l → ∀ i j, IdealClears J (Z l i j))
    (hb : 0 ≤ B)
    (hsize : ∀ l, boundedLetter m l → ∀ (σ : K →+* ℂ) i j, ‖σ (Z l i j)‖ ≤ B)
    (hr : r ≤ ρ * N) (he : ε ≤ δ)
    (h : ∃ M : Matrix X X ℂ, (ideal - M).rank * N ≤ r ∧
      ∀ i j, ‖M i j - τ (((digitLetters m d).map Z).prod i j)‖ ≤ ε) :
    let letter := ((digitLetters m d).map Z).prod
    (∀ i j, IdealClears (J ^ (k * (3 * 2^k))) (letter i j)) ∧
    (∀ (σ : K →+* ℂ) i j, ‖σ (letter i j)‖ ≤
      ((Fintype.card X : ℝ) * B + 1)^(k * (3 * 2^k))) ∧
    ∃ M : Matrix X X ℂ, (ideal - M).rank ≤ ρ ∧ ∀ i j, ‖M i j - τ (letter i j)‖ ≤ δ := by
  obtain ⟨hc,hs⟩ := wordLocal Z (digitLetters m d) (digitLetters_length m d).le
    (fun l hl => hz l (digitLetters_bounded d hd l hl)) hb
    (fun l hl => hsize l (digitLetters_bounded d hd l hl))
  obtain ⟨M,hm,hm'⟩ := h
  exact ⟨hc,hs,M,Nat.le_of_mul_le_mul_right (hm.trans hr) (NeZero.pos N),
    fun i j => (hm' i j).trans he⟩

end Q484.Tensor
