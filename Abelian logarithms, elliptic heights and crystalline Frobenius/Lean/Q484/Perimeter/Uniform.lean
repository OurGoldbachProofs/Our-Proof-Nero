import Q484.Perimeter.UniformGrid
import Q484.Perimeter.UniformLaw
import Q484.Perimeter.TreeSites
import Q484.Spectral.ProbeGatherBound
import Q484.Spectral.TargetKirszbraun

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

theorem TreeSpan.nonneg {S : Type} {p : S → ℝ × ℝ} {V : Set S} {L : ℝ}
    (tree : TreeSpan p V L) : 0 ≤ L := by
  induction tree with
  | root => exact le_rfl
  | step _ _ _ ih => exact add_nonneg ih (Real.sqrt_nonneg _)

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Uniform network inequality, with the finite terminal theorem and the
extension property as external geometric inputs. -/
theorem uniform_from_selector {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M L : ℝ) (hL : 0 ≤ L)
    (selector : ∀ [Nontrivial S], ProbeNetworkLaw (targetImages targets) →
      ∀ f, targetImages targets f →
        f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) ≤ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  intro Y ρ hr
  let χ := siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)
  have hχ : 0 ≤ χ := by
    rcases isEmpty_or_nonempty S with h | h
    · simp [χ]
    let j := Classical.arbitrary S
    letI : ∀ k, Nonempty (A k) := fun k => Fintype.card_pos_iff.mp (ha k)
    letI : ∀ i, Nonempty (D i) := fun i =>
      ⟨(read i).symm (fun k _ => Classical.arbitrary (A k))⟩
    have hc : (1 : ℝ) ≤ Fintype.card (∀ i, D i) := by
      exact_mod_cast (show 1 ≤ Fintype.card (∀ i, D i) from Fintype.card_pos)
    exact mul_nonneg ((Real.sqrt_nonneg _).trans (length_le_siteDiameter p j j))
      (div_nonneg (log_nonneg hc) (log_nonneg (by norm_num)))
  rcases subsingleton_or_nontrivial S with h | h
  · haveI : IsEmpty J := ⟨fun k => by
      obtain ⟨u,_,v,_,hne⟩ := hs k
      exact hne (Subsingleton.elim _ _)⟩
    have he : 0 ≤ frob (Y-Z-G) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    have hρ : 0 ≤ ρ := add_nonneg
      (div_nonneg (log_nonneg (le_add_of_nonneg_right (mul_nonneg (by norm_num) he)))
        (log_nonneg (by norm_num))) (by positivity)
    rw [Finset.sum_of_isEmpty]
    exact add_nonneg (add_nonneg hM (mul_nonneg hρ hχ))
      (mul_nonneg hL (patternEntropy_nonneg ⟨hρ, by linarith⟩))
  have net := uniform_network_law targets ord (fun T ht => (ext T ht).extension) terminal
  refine uniform_grid_bound p hp support A ha (fun k => (hs k).nonempty) D read Z G b q
    hZ hG _ net M χ L hM hχ hL hq ?_ hr
  intro f hf
  have sel := selector net f hf
  obtain ⟨T,ht,a,y,hf'⟩ := hf
  have gather (V : (∀ i, D i) → ℂ) : f.cost S p D V ≤ χ := by
    let j := Classical.arbitrary S
    apply probeGatherDiameterAll f p D V j
    · rw [hf'.value, (ord T ht).zero, mul_zero]
    intro hn
    rw [hf'.value]
    change a * T.cost S (fun _ => y (p j)) D V = 0
    rw [(ord T ht).collapse S (y (p j)) D V hn, mul_zero]
  refine ⟨?_,gather _,gather _,sel⟩
  rw [hf'.value]
  exact bound T ht a hf'.positive (y ∘ p)
    (fun i k => (hf'.metric _ _).symm.le.trans (f.short _ _))


theorem uniform_network {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M L : ℝ) (tree : TreeSpan p Set.univ L) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
        L * patternEntropy ρ := by
  exact uniform_from_selector p hp support A ha hs D read Z G b q hZ hG hq targets ord ext
    terminal M L tree.nonneg (fun net f hf => uniform_tree_sites net f hf p tree) hM bound

end
end Q484.Perimeter

#print axioms Q484.Perimeter.uniform_network
