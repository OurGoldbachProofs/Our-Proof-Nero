import Q484.Tensor.ProbeEveryNormal
import Q484.Tensor.ProbeOneDistance

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

structure ProbeTargetData (T : ImageTarget) : Prop where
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
  normal : ∀ (R : Type) [Fintype R] [Nontrivial R] (y : R → T.Y),
    Function.Injective y → ∃ (H : OrdinarySystem R) (t : ℝ), 0 ≤ t ∧
      ∀ (I : Type) [Fintype I] (g : I → R) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (y ∘ g) D V = t * (log (H.placed g D V) / log 2)
  wire : ∀ y z : T.Y, y ≠ z →
    T.cost Bool (fun b => if b then z else y) (fun _ => ZMod 2)
      (fun u => wireEnd (u false) (u true)) = T.dist y z
  seed : Nonempty (OrdinarySystem Bool)

theorem ProbeTargetData.ordinary {T : ImageTarget} (h : ProbeTargetData T) :
    T.ordinary where
  nonneg := h.nonneg
  self := h.self
  zero := h.zero
  collapse := h.collapse
  transport := h.transport
  normal := probeEveryNormal T h.normal h.collapse h.seed
  wire := probeOneDistance T (probeEveryNormal T h.normal h.collapse h.seed)
    h.collapse h.self h.wire

end Q484.Tensor
