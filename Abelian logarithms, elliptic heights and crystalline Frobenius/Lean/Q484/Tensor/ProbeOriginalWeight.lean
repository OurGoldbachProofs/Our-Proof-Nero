import Q484.Spectral.ProductGrid
import Q484.Spectral.FinitePlanar
import Q484.Spectral.IncidentProduct
import Q484.Spectral.FullDiagonal

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

variable {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}

theorem probeOriginalWeight (G : Γ → WholePlane Δ) (shared : ∀ γ, (G γ).diagonals)
    (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < Δ (Set.range p)) (D : S → Type) [∀ i, Fintype (D i)]
    (J : Type) [Fintype J] (support : J → Set S) (hs : ∀ j, (support j).Nonempty)
    (A : J → Type) [∀ j, Fintype (A j)] (ha : ∀ j, 0 < Fintype.card (A j))
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)) :
    ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (Δ (Set.range p)) D
      (fun x => if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j
        then 1 else 0) =
      ∑ j, (log (Fintype.card (A j)) / log 2) * Δ (p '' support j) := by
  let inst : ∀ j, Nonempty (A j) := fun j => Fintype.card_pos_iff.mp (ha j)
  have he : (fun x : ∀ i, D i =>
      ((if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j
        then 1 else 0 : ℝ) : ℂ)) =
      fun x => siteProduct (d := fun j i => i ∈ support j → A j)
        (fun j => fullDiagonal (support j) (A j)) (fun i => read i (x i)) := by
    funext x
    unfold siteProduct
    split
    · rename_i hx
      obtain ⟨a,ha'⟩ := hx
      rw [Complex.ofReal_one]
      symm
      refine Finset.prod_eq_one fun j _ => ?_
      change fullDiagonal (support j) (A j) (fun i => read i (x i) j) = 1
      unfold fullDiagonal
      apply if_pos
      exact ⟨a j, fun i h => ha' i j h⟩
    · rename_i hx
      have hn : ¬ ∀ j, ∃ b : A j, ∀ i (h : i ∈ support j), read i (x i) j h = b := by
        intro hall
        choose a h using hall
        exact hx ⟨a, fun i j => h j i⟩
      obtain ⟨j,hj⟩ := not_forall.mp hn
      rw [Complex.ofReal_zero]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      change fullDiagonal (support j) (A j) (fun i => read i (x i) j) = 0
      unfold fullDiagonal
      apply if_neg
      exact hj
  unfold ordinaryEnvelope
  rw [he]
  suffices h : ∀ f : Γ → ℝ, ∀ b : ℝ, (∀ γ, f γ = b) → (⨆ γ, f γ) = b by
    apply h
    intro γ
    let P := (G γ).atSites S p hp ap
    rw [P.relabel (D := D) (E := fun i => ∀ j, i ∈ support j → A j) read,
      P.mult J (fun j i => i ∈ support j → A j)
        (fun j => fullDiagonal (support j) (A j)),
      Real.log_prod, Finset.sum_div, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact (shared γ S p hp ap (support j) (hs j) (A j)).trans (mul_comm _ _)
    · intro j _
      exact (fullDiagonal_positive P (support j) (A j)).ne'
  intro f b hf
  obtain ⟨γ⟩ := ‹Nonempty Γ›
  refine le_antisymm (ciSup_le fun i => (hf i).le) ((hf γ).ge.trans (le_ciSup ?_ γ))
  exact ⟨b, by rintro _ ⟨i,rfl⟩; exact (hf i).le⟩

theorem probeOriginalWeightFinite (δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B : Set (ℝ × ℝ), A.Finite → A.Nonempty → B.Finite → B.Nonempty →
      convexHull ℝ A = convexHull ℝ B → δ A = δ B)
    (G : Γ → WholePlane (finiteHullExtension δ)) (shared : ∀ γ, (G γ).diagonals)
    (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ap : 0 < finiteHullExtension δ (Set.range p)) (D : S → Type) [∀ i, Fintype (D i)]
    (J : Type) [Fintype J] (support : J → Set S) (hs : ∀ j, (support j).Nonempty)
    (A : J → Type) [∀ j, Fintype (A j)] (ha : ∀ j, 0 < Fintype.card (A j))
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)) :
    ordinaryEnvelope (fun γ => (G γ).atSites S p hp ap) (finiteHullExtension δ (Set.range p)) D
      (fun x => if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (x i) j h = a j
        then 1 else 0) =
      ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j) := by
  rw [probeOriginalWeight G shared S p hp ap D J support hs A ha read]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finiteHullExtension_eq δ hull _ ((Set.toFinite (support j)).image p) ((hs j).image p)]

end
end Q484.Tensor
