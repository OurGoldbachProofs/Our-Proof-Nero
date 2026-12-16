import Q484.Tensor.PathValues
import Q484.Tensor.Station

namespace Q484.Tensor
open MvPolynomial

variable {I J W U R S V F K : Type*} [Fintype I] [DecidableEq I]

noncomputable def weightedWords [CommSemiring R]
    (s : Finset W) (w : W → R) (c : Matrix I J R) (letters : W → List U)
    (A : U → Matrix I I R) (E : W → Matrix I J R) : Matrix I J R :=
  Matrix.of fun i j => c i j +
    ∑ k ∈ s, w k * (((letters k).map A).prod * E k) i j

theorem weightedWords_map [CommSemiring R] [CommSemiring S]
    (σ : R →+* S) (s : Finset W) (w : W → R) (c : Matrix I J R)
    (letters : W → List U) (A : U → Matrix I I R) (E : W → Matrix I J R) :
    (weightedWords s w c letters A E).map σ =
      weightedWords s (fun k => σ (w k)) (c.map σ) letters
        (fun u => (A u).map σ) (fun k => (E k).map σ) := by
  ext i j
  simp only [weightedWords, Matrix.of_apply, Matrix.map_apply, map_add, map_sum, map_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simpa only [Matrix.map_apply, List.map_map, Function.comp_def] using
    congrArg (fun M : Matrix I J S => M i j) (pathValuesMap σ ((letters k).map A) (E k))

variable [Field F] [NormedField K]

theorem weightedWords_pair (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset W) (w : W → F) (c : Matrix I J F) (letters : W → List U)
    (A : U → Matrix I I F) (E : W → Matrix I J F)
    (L : U → Matrix I I (MvPolynomial V F)) (D : W → Matrix I J (MvPolynomial V F))
    (x : V → K) {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ k ∈ s, ‖σ (w k)‖ ≤ B) (hc : ∀ i j, ‖σ (c i j)‖ ≤ B * B ^ (n+1))
    (hl : ∀ k ∈ s, (letters k).length ≤ n)
    (ha : ∀ u i j, localPair B δ (σ (A u i j)) (eval x (MvPolynomial.map σ (L u i j))))
    (he : ∀ k ∈ s, ∀ i j, localPair B δ (σ (E k i j)) (eval x (MvPolynomial.map σ (D k i j))))
    (i : I) (j : J) :
    localPair (B * B ^ (n+1)) (B * (δ * B ^ n))
      ((weightedWords s w c letters A E).map σ i j)
      (eval x ((weightedWords s (fun k => C (w k)) (c.map C) letters L D).map
        (MvPolynomial.map σ) i j)) := by
  rw [weightedWords_map, weightedWords_map]
  simp only [weightedWords, Matrix.of_apply, Matrix.map_apply, MvPolynomial.map_C]
  refine stationLocalPair ultra s (fun k => σ (w k)) (c.map σ)
    (fun k => (letters k).map fun u => (L u).map (MvPolynomial.map σ))
    (fun k => (D k).map (MvPolynomial.map σ))
    (fun k => (letters k).map fun u => (A u).map σ) (fun k => (E k).map σ)
    x (n := n) hB hd hw hc (fun k hk => by simpa using hl k hk) ?_ he i j
  intro k _
  induction letters k with
  | nil => exact .nil
  | cons u us ih => exact .cons (ha u) ih

theorem weightedWords_chain {Z : Type*} (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (zs : List Z) (s : Z → Finset W) (w : Z → W → F) (c : Z → Matrix I I F)
    (letters : Z → W → List U) (last : Z → W → U)
    (A : U → Matrix I I F) (L : U → Matrix I I (MvPolynomial V F))
    (x : V → K) {B δ : ℝ} {n : ℕ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ z k, k ∈ s z → ‖σ (w z k)‖ ≤ B)
    (hc : ∀ z i j, ‖σ (c z i j)‖ ≤ B * B ^ (n+1))
    (hl : ∀ z k, k ∈ s z → (letters z k).length ≤ n)
    (ha : ∀ u i j, localPair B δ (σ (A u i j)) (eval x (MvPolynomial.map σ (L u i j)))) :
    List.Forall₂ (fun (Y : Matrix I I K) (P : Matrix I I (MvPolynomial V K)) =>
      ∀ i j, localPair (B * B ^ (n+1)) (B * (δ * B ^ n)) (Y i j) (eval x (P i j)))
      ((zs.map fun z => weightedWords (s z) (w z) (c z) (letters z) A
        (fun k => A (last z k))).map (fun M => M.map σ))
      ((zs.map fun z => weightedWords (s z) (fun k => C (w z k)) ((c z).map C)
        (letters z) L (fun k => L (last z k))).map (fun M => M.map (MvPolynomial.map σ))) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    exact .cons (weightedWords_pair σ ultra (s z) (w z) (c z) (letters z) A
      (fun k => A (last z k)) L (fun k => L (last z k)) x hB hd
      (hw z) (hc z) (hl z) ha (fun k _ => ha (last z k))) ih

end Q484.Tensor
