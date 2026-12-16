import Q484.Smooth.LabelLocal
namespace Q484.Smooth
open Q484.Compression
section
variable {k N m : ℕ} [NeZero N] {V Y : Type*} [AddCommGroup V] [Module ℂ V]
  [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 1200000 in
theorem selectionFixed (S : Finset (Finset (Fin k))) (q : ↥S → V)
    (h : Finset.univ ∈ S) (T : V → Matrix Y Y ℂ)
    (ht : T 0 = 1) (ha : ∀ a b, T (a+b) = T a * T b)
    (u : ℤ) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) (heq : u = ∑ j, ∏ i, digitFactor m (d j) j i) :
      (((digitLetters m d).map (selectionAlphabet N S q T)).prod -
        digitAction N k (q ⟨Finset.univ,h⟩) T u).rank * N ≤
        k * (Fintype.card (Y × (Fin k → Fin N)) * (2^k * (k*m))) := by
  obtain ⟨g,hg,he⟩ := phase_missing S q h
  have eq : selectionAlphabet N S q T = mixedAlphabet N (q ⟨Finset.univ,h⟩) g T := by
    unfold selectionAlphabet mixedAlphabet
    simp only [he, prodPhase_apply]
  have hz : digitAction N k (q ⟨Finset.univ,h⟩) T 0 = 1 := by
    simp only [digitAction, Int.cast_zero, zero_smul, ht]
    exact Matrix.blockDiagonal_one
  have hadd (a b : ℤ) : digitAction N k (q ⟨Finset.univ,h⟩) T (a+b) =
      digitAction N k (q ⟨Finset.univ,h⟩) T a * digitAction N k (q ⟨Finset.univ,h⟩) T b := by
    unfold digitAction
    rw [← Matrix.blockDiagonal_mul, Int.cast_add, add_smul, ha]
  have ht' := translationProduct _ hz hadd (fun j => ∏ i, digitFactor m (d j) j i)
  rw [← heq] at ht'
  rw [eq,digitLetters_prod,← ht']
  exact digitProductRank_scaled _ _ (fun j =>
    mixedDigit (q ⟨Finset.univ,h⟩) g hg T ht ha _ (hd j))
end

set_option maxHeartbeats 2600000 in
theorem orbitFixed {H n N s k m : ℕ} [NeZero N] {Y F I K V X W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module ℂ W]
    [Field K] [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    (e : I ≃ Fin H × Y) (f : (Fin n → Fin N) ↪ F)
    (A : Matrix Y F ℂ) (D : Matrix F Y ℂ) (hda : D * A = 1)
    (T : V → Matrix Y Y ℂ) (hT : ∀ x y, T (x+y) = T x * T y)
    (p : (Fin n → ℤ) →+ V) (y₀ : Y → ℂ)
    (hA : ∀ y i, A y (f i) = (T (p (fun r => (i r).val))).mulVec y₀ y)
    (t : Fin (n*s) × Bool) (u : ℤ) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) (heq : u = ∑ j, ∏ i, digitFactor m (d j) j i)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S) (q : ↥S → W)
    (G : W → Matrix X X ℂ) (hg : G 0 = 1) (hadd : ∀ x y, G (x+y) = G x * G y)
    (C : Matrix I (X × (Fin k → Fin N)) ℂ) (R : Matrix (X × (Fin k → Fin N)) I ℂ)
    (hc : C * R = 1) (hr : R * C = 1)
    (hq : C * digitAction N k (q ⟨Finset.univ,h⟩) G u * R =
      distinguishedLift e (T (p (-(Pi.single (gridActive t) u)))))
    (σ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let P := fun l => C * selectionAlphabet N S q G l * R

    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, boundedLetter m l → (Z l).map σ = P l + L l + ε l) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖ε l i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card Y - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            ((digitLetters m d).map fun l => (L l).rank).sum * N ∧
        ∀ i j, ‖M i j - σ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            B^(k * (3 * 2^k)) * δ := by
  intro P
  have hw := selectionFixed (N := N) S q h G hg hadd u d hd heq
  have hlen := digitLetters_length m d
  intro Z L ε hs ha hb herr
  have hrev := wordConjugate_rank (selectionAlphabet N S q G) C R hc hr (digitLetters m d) _ hw
  rw [hq] at hrev
  let w := digitLetters m d
  have loc (l : {l // l ∈ w}) := digitLetters_bounded d hd l.val l.property
  have wh := orbitWord e f A D hda T hT p y₀ hA t u σ
    (fun l : {l // l ∈ w} => Z l.val) (fun l => P l.val)
    (fun l => L l.val) (fun l => ε l.val) w.attach B δ hB hδ
    (fun l => hs _ (loc l)) (fun l => ha _ (loc l))
    (fun l => hb _ (loc l)) (fun l => herr _ (loc l))
    (k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m)))) (by
      rw [List.attach_map_val]; exact hrev)
  have aux (g : ((Fin k → ℤ) ⊕ Finset (Fin k)) → ℕ) :
      w.attach.map (fun l => g l.val) = w.map g := by rw [List.attach_map_val]
  have ranks : w.attach.map (fun l => (L l.val).rank) = w.map (fun l => (L l).rank) :=
    aux (fun l => (L l).rank)
  rw [ranks] at wh
  simpa only [List.attach_map_val, List.length_attach, w, hlen] using wh

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3900000 in
theorem labelFixed {H n N s k m J : ℕ} [NeZero N] {σ Λ F K : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × JetIndex (fullᶜ).card J) ≃ Fin H)
    (a : ↥full → Λ → (Fin n → ℤ) →+ ℂ) (b : ↥full → (Fin n → ℤ) →+ ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r, fullColumn m (a r) (b r) (fun j => (i j).val) (y r))
    (t : Fin (n*s) × Bool) (u : ℤ) (d : Fin k → ℤ) (hd : ∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) (heq : u = ∑ j, ∏ i, digitFactor m (d j) j i)
    (S : Finset (Finset (Fin k))) (h : Finset.univ ∈ S)
    (q : ↥S → ((↥full → Λ) → ℂ × (σ → ℂ)))
    (hq : q ⟨Finset.univ,h⟩ = labelDirection full a b (Pi.single (gridActive t) 1))
    (U V : Matrix (Fin H) (Fin H) ℂ) (huv : U * V = 1) (hvu : V * U = 1)
    (τ : K →+* ℂ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    let X := RetainedBox full m J × (↥full → Λ)
    let I := X × (Fin k → Fin N)
    let e := passiveEquiv (orbitEquiv full m J Λ) idx
    let C := passiveChange e U
    let R := passiveChange e V
    let P := fun l => C * selectionAlphabet N S q (labelAction full m J) l * R

    ∀ (Z : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I K)
      (L ε : ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix I I ℂ),
      (∀ l, boundedLetter m l → (Z l).map τ = P l + L l + ε l) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖P l i j + ε l i j‖ ≤ B) →
      (∀ l, boundedLetter m l → ∀ i j, ‖ε l i j‖ ≤ δ) →
      ∃ M : Matrix I I ℂ,
        (distinguishedLift e (fullWaveTerm f A D t u) - M).rank * N ≤
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            ((digitLetters m d).map fun l => (L l).rank).sum * N ∧
        ∀ i j, ‖M i j - τ (((digitLetters m d).map Z).prod i j)‖ ≤
          (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            B^(k * (3 * 2^k)) * δ := by
  intro X I e C R
  obtain ⟨hc,hr,hcr⟩ := passiveChange_spec e U V huv hvu
  refine orbitFixed e f A D hda (prodOrbit m a b) (prodOrbit_add m a b)
    (-(AddMonoidHom.id (Fin n → ℤ))) (fun i => ∏ r, fullColumn m (a r) (b r) 0 (i r))
    (fun y i => (hA y i).trans (productColumn full m a b _ y).symm)
    t u d hd heq S h q (labelAction full m J) (labelAction_zero full m J)
    (labelAction_add full m J) C R hc hr ?_ τ B δ hB hδ
  rw [hq, passiveOrbit full m J a b _ u idx]
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply, neg_neg]
  exact hcr _

end Q484.Smooth







