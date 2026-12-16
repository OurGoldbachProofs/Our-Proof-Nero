import Q484.Tensor.ProbeAlphabet

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J A : Type} {P : J → FixedPorts r R} {U : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)

def probeJoin : PortChoice (Sum.elim P U) g where
  star := Sum.elim c.star d.star
  mem := by
    rintro (j | a)
    · exact c.mem j
    · exact d.mem a
  largest := by
    rintro (j | a)
    · exact c.largest j
    · exact d.largest a

private def splitSum (F : J ⊕ A → Type) :
    (∀ i, F i) ≃ (∀ j, F (.inl j)) × (∀ a, F (.inr a)) where
  toFun f := (fun j => f (.inl j), fun a => f (.inr a))
  invFun x := fun i => match i with
    | .inl j => x.1 j
    | .inr a => x.2 a
  left_inv f := by funext i; cases i <;> rfl
  right_inv x := rfl

def probeRows : cellRows (probeJoin c d) ≃ cellRows c × cellRows d :=
  splitSum (fun i => ↥(((Sum.elim P U) i).sites.erase ((probeJoin c d).star i)) →
    ZMod ((Sum.elim P U) i).m)

def probeCols (P : J → FixedPorts r R) (U : A → FixedPorts r R) :
    (∀ i, ZMod ((Sum.elim P U) i).m) ≃ (∀ j, ZMod (P j).m) × (∀ a, ZMod (U a).m) :=
  splitSum (fun i => ZMod ((Sum.elim P U) i).m)

theorem probeMatrix_entry [Fintype J] [Fintype A]
    (x : cellRows (probeJoin c d)) (y : ∀ i, ZMod ((Sum.elim P U) i).m) :
    latticeCellMatrix (probeJoin c d) x y =
      latticeCellMatrix c (probeRows c d x).1 (probeCols P U y).1 *
      latticeCellMatrix d (probeRows c d x).2 (probeCols P U y).2 := by
  unfold latticeCellMatrix
  rw [Fintype.prod_sum_type]
  <;> rfl

theorem probeEquiv_left (z : ∀ s, latticeSiteAlphabet (Sum.elim P U) s) :
    ((probeRows c d (latticeCellEquiv (probeJoin c d) z).1).1,
     (probeCols P U (latticeCellEquiv (probeJoin c d) z).2).1) =
      latticeCellEquiv c (fun s => (probeAlphabet P U s (z s)).1) := rfl

theorem probeEquiv_right (z : ∀ s, latticeSiteAlphabet (Sum.elim P U) s) :
    ((probeRows c d (latticeCellEquiv (probeJoin c d) z).1).2,
     (probeCols P U (latticeCellEquiv (probeJoin c d) z).2).2) =
      latticeCellEquiv d (fun s => (probeAlphabet P U s (z s)).2) := rfl

end
end Q484.Tensor
