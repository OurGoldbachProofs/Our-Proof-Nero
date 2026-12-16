import Q484.Smooth.GlobalShiftIdeal
import Q484.CompareFull.ExpandShift
import Q484.Smooth.GlobalShiftActive
import Q484.Smooth.WordLocal
import Q484.Stopping.TargetGridKey

namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

abbrev BoundedFrequency (d m : ℕ) := {u : Fin d → ℤ // ∀ j, (u j).natAbs ≤ m}
abbrev UnitSign := {a : ℤ // a.natAbs = 1}
abbrev SingleAlphabet (R : Type) (d m : ℕ) := (R × BoundedFrequency d m) ⊕ UnitSign
abbrev RawDigit (k : ℕ) := (Fin k → ℤ) ⊕ Finset (Fin k)

def rawSign {k : ℕ} (s : Finset (Fin k)) : UnitSign :=
  ⟨-((-1:ℤ)^(k-s.card)), by simp [Int.natAbs_pow]⟩

variable {k d m slots J : ℕ} {β I G K : Type} [Field K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))

variable (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
  (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
  (right : UnitSign → Matrix
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)

def singleLetters : SingleAlphabet R d m → Matrix Rows Rows K :=
  Sum.elim (fun p => fieldOriginalShift T Y p.1 (left p.1 p.2)) right

def activeFrequency (p : Fin k → β × Fin d) (z : Fin k → ℤ) (r : R) :
    BoundedFrequency d m :=
  if hz : ∀ a, (z a).natAbs ≤ m then
    ⟨fun j => activeShift (activeEmbedding idx p) z (idx.symm (r.1,r.2,j)), by
      intro j
      change (activeShift (activeEmbedding idx p) z (idx.symm (r.1,r.2,j))).natAbs ≤ m
      obtain ⟨a,ha⟩ := (activePick (activeEmbedding idx p)).surjective (idx.symm (r.1,r.2,j))
      rw [← ha]
      cases a with
      | inl i => simpa [activeShift] using hz i
      | inr i => simp [activeShift]⟩
  else ⟨fun _ => 0, by simp⟩

theorem activeFrequency_val (p : Fin k → β × Fin d) (z : Fin k → ℤ)
    (hz : ∀ a, (z a).natAbs ≤ m) (r : R) (j : Fin d) :
    (activeFrequency (m := m) idx p z r).val j =
      activeShift (activeEmbedding idx p) z (idx.symm (r.1,r.2,j)) := by
  simp only [activeFrequency, dif_pos hz]

theorem activeFrequency_off (p : Fin k → β × Fin d) (z : Fin k → ℤ)
    (r : R) (hr : r.2 ≠ (p r.1).1) (j : Fin d) :
    activeShift (activeEmbedding idx p) z (idx.symm (r.1,r.2,j)) = 0 := by
  apply activeShift_rest (activeEmbedding idx p) z
    ⟨idx.symm (r.1,r.2,j), ?_⟩
  rintro ⟨a,ha⟩
  have he : (a,p a) = (r.1,r.2,j) := idx.symm.injective ha
  have h₁ : a = r.1 := congrArg Prod.fst he
  subst a
  exact hr (congrArg (fun x => x.2.1) he).symm

/-- At selected registers we retain the given operator even for zero frequency. -/
def jointFactors (p : Fin k → β × Fin d)
    (L : R → BoundedFrequency d m → Matrix F F K) (z : Fin k → ℤ) (r : R) : Matrix F F K :=
  if r.2 = (p r.1).1 then L r (activeFrequency idx p z r) else 1

def rawExpansion (_ : I) (w : I × RawDigit k) : List (SingleAlphabet R d m) :=
  match w.2 with
  | .inl z =>
    (List.ofFn fun a : Fin k => (a,(pick w.1 a).1)).map
      (fun r => .inl (r, activeFrequency idx (pick w.1) z r))
  | .inr s => [.inr (rawSign s)]

def rawLetters (w : I × RawDigit k) : Matrix Rows Rows K :=
  match w.2 with
  | .inl z => globalBlocks (fun _ : Y => globalShiftJointField T (jointFactors idx (pick w.1) left z))
  | .inr s => right (rawSign s)

theorem expandAlphabet (hk : 0 < k) (t : I) (l : RawDigit k) (_hl : boundedLetter m l) :
    (rawExpansion (m := m) idx pick t (t,l)).length ≤ k ∧
    rawLetters T Y idx pick left right (t,l) =
      ((rawExpansion (m := m) idx pick t (t,l)).map (singleLetters T Y left right)).prod := by
  cases l with
  | inr s =>
    simp only [rawExpansion, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact ⟨hk,rfl⟩
  | inl z =>
    constructor
    · simp [rawExpansion]
    · let p := pick t
      let U := jointFactors idx p left z
      have hs : ∀ r : R, r.2 ≠ (p r.1).1 → U r = 1 := by
        intro r hr
        simp [U,jointFactors,hr]
      refine (expandShift T Y (fun a => (p a).1) U hs).trans ?_
      simp only [rawExpansion,List.map_map,List.map_ofFn,Function.comp_def]
      congr 2
      funext a
      simp [singleLetters,U,jointFactors,p]

variable [Group G] [CharZero K] {N : ℕ} [NeZero N]
  (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
  (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
  (M : Fin k × β → Matrix (Fin d) (Fin d) ℂ)

def frequencyIdeal (J : ℕ) (r : R) (u : BoundedFrequency d m) :=
  globalShiftLetter J
    (fun y => τ (globalShiftChar (χ r) (q r) (hq r)
      (fun i => -(u.val i : ZMod N)) y : K))
    (M r *ᵥ (fun i => -(u.val i : ℂ)))

theorem inactiveIdeal (p : Fin k → β × Fin d) (z : Fin k → ℤ)
    (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    (r : R) (hr : r.2 ≠ (p r.1).1) (J : ℕ) :
    globalShiftIdeal τ J χ q hq M idx (activeShift (activeEmbedding idx p) z) r = 1 := by
  let U := simplexSampleU τ (χ r) J (1 : Matrix (Fin d) (Fin d) ℂ) (q r)
  let V := simplexSampleD τ (χ r) J (1 : Matrix (Fin d) (Fin d) ℂ) (q r)
  obtain ⟨hQ,_,_⟩ := simplexFourier τ (χ r) (hχ r)
  have huv : U * V = 1 :=
    (multiSample_inverse (simplexP τ (χ r)) (simplexQ τ (χ r))
      (fun g (i : JetIndex d J) => simplexNode (1 : Matrix (Fin d) (Fin d) ℂ) (q r g) i)
      (fun g => simplexInverse (J := J)
        (simplexInterpolant (1 : Matrix (Fin d) (Fin d) ℂ) (q r g))) hQ
      (fun g => simplexInterpolant_inverse (1 : Matrix (Fin d) (Fin d) ℂ)
        1 (one_mul _) (q r g))).2
  have hzero : globalShiftIdeal τ J χ q hq M idx (activeShift (activeEmbedding idx p) z) r =
      globalShiftLetter J (fun y => τ (globalShiftChar (χ r) (q r) (hq r) 0 y : K))
        (0 : Fin d → ℂ) := by
    simp only [globalShiftIdeal, activeFrequency_off idx p z r hr, Int.cast_zero, neg_zero]
    rw [show (fun _ : Fin d => (0:ℂ)) = 0 from rfl, Matrix.mulVec_zero]
    all_goals rfl
  rw [hzero]
  let A := globalShiftLetter J (fun y => τ (globalShiftChar (χ r) (q r) (hq r) 0 y : K))
    (0 : Fin d → ℂ)
  have ha : A * U = U := by
    ext i f : 1
    refine globalShiftLetter_column τ (χ r) J (1 : Matrix (Fin d) (Fin d) ℂ) (q r)
      _ _ f f ?_ ?_ i
    · exact simplexP_shift τ (χ r) (q r) (hq r) (hqmul r) (hχmul r)
        (u := 0) (f := f.2) (f' := f.2) (add_zero _).symm
    · exact (add_zero _).symm
  exact calc
    A = A * (U * V) := by rw [huv,mul_one]
    _ = 1 := by rw [← mul_assoc,ha,huv]

theorem jointFactorsSplit (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a b, q r (a*b) = q r a + q r b)
    (hχmul : ∀ r a b, χ r (a*b) = χ r a * χ r b)
    {bad : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hleft : ∀ r u, ∃ L E : Matrix F F ℂ,
      (left r u).map τ = frequencyIdeal τ χ q hq M J r u + L + E ∧
      L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε)
    (t : I) (z : Fin k → ℤ) (hz : ∀ a, (z a).natAbs ≤ m) :
    ∃ U : R → Matrix F F K,
      rawLetters T Y idx pick left right (t,.inl z) =
        globalBlocks (fun _ : Y => globalShiftJointField T U) ∧
      ∀ r, ∃ L E : Matrix F F ℂ, (U r).map τ =
        globalShiftIdeal τ J χ q hq M idx (activeShift (activeEmbedding idx (pick t)) z) r +
        L + E ∧ L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  refine ⟨jointFactors idx (pick t) left z,rfl,?_⟩
  intro r
  by_cases hr : r.2 = (pick t r.1).1
  · obtain ⟨L,E,he,hL,hE⟩ := hleft r (activeFrequency idx (pick t) z r)
    refine ⟨L,E,?_,hL,hE⟩
    simp only [jointFactors, if_pos hr, he, frequencyIdeal, globalShiftIdeal,
      activeFrequency_val idx (pick t) z hz]
  · refine ⟨0,0,?_,by simp,fun i j => by simpa using hε⟩
    rw [inactiveIdeal idx τ χ q hq M (pick t) z hχ hqmul hχmul r hr J]
    simp only [jointFactors, if_neg hr, add_zero]
    ext i j : 1
    simp [Matrix.one_apply]

open Q484.Compression
def jetRight {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ) (L J : ℕ)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ) (a : UnitSign) :=
  globalBlocks (fun y : Subtype P => globalJet full m L J
    (fun i j => (a.val : K) * v i j) χ (ζ ^ a.val) q y.val)

theorem rawLetters_right (t : I) (s : Finset (Fin k)) :
    rawLetters T Y idx pick left right (t,.inr s) = right (rawSign s) := rfl

#print axioms expandAlphabet
#print axioms jointFactorsSplit
end
end Q484.CompareFull



