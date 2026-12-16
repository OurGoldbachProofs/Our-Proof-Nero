import Q484.Tensor.ProbeImage
import Q484.Spectral.FullDiagonal

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
noncomputable section

structure ImageTarget where
  Y : Type
  dist : Y → Y → ℝ
  cost : ∀ (S : Type) [Fintype S], (S → Y) →
    ∀ (D : S → Type) [∀ i, Fintype (D i)], ((∀ i, D i) → ℂ) → ℝ

structure ImageTarget.realizes (T : ImageTarget) (f : ProbeImage) (a : ℝ)
    (p : ℝ × ℝ → T.Y) : Prop where
  positive : 0 < a
  metric : ∀ x y, f.metric x y = a * T.dist (p x) (p y)
  value : ∀ (S : Type) [Fintype S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    f.cost S x D V = a * T.cost S (p ∘ x) D V

def targetImages (targets : Set ImageTarget) (f : ProbeImage) : Prop :=
  ∃ T ∈ targets, ∃ a p, T.realizes f a p

structure ImageTarget.ordinary (T : ImageTarget) : Prop where
  nonneg : ∀ x y, 0 ≤ T.dist x y
  self : ∀ x, T.dist x x = 0
  zero : ∀ (S : Type) [Fintype S] (x : S → T.Y)
    (D : S → Type) [∀ i, Fintype (D i)], T.cost S x D 0 = 0
  collapse : ∀ (S : Type) [Fintype S] (y : T.Y)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
    V ≠ 0 → T.cost S (fun _ => y) D V = 0
  transport : ∀ (S : Type) [Fintype S] (x y : S → T.Y)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
    T.cost S y D V ≤ T.cost S x D V +
      ∑ i, T.dist (x i) (y i) * (log (Fintype.card (D i)) / log 2)
  normal : ∀ (S : Type) [Fintype S] [Nontrivial S] (x : S → T.Y),
    ∃ (Q : OrdinarySystem S) (t : ℝ), 0 ≤ t ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost S x D V = t * (log (Q.value D V) / log 2)) ∧
      ∀ (I : Type) [Fintype I] (e : I → S) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (x ∘ e) D V = t * (log (Q.placed e D V) / log 2)
  wire : ∀ {r : ℕ} (x : Fin r → T.Y) (i j : Fin r), i ≠ j →
    T.cost (Fin r) x (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)
      (fullDiagonal (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) = T.dist (x i) (x j)

def ImageTarget.extension (T : ImageTarget) : Prop :=
  ∀ (S : Type) [Fintype S] (x : S → ℝ × ℝ) (a : ℝ), 0 < a →
    ∀ y : S → T.Y, (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
    ∃ p : ℝ × ℝ → T.Y, p ∘ x = y ∧
      ∀ u v, a * T.dist (p u) (p v) ≤ cartesianLength u v

end
end Q484.Spectral
