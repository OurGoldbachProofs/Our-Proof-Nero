import Q484.Spectral.WireCorrection

namespace Q484.Spectral
noncomputable section
open scoped Classical

def mainSource (C H : Type) : Bool × Bool → Type
  | (false,false) => C
  | (false,true) => H
  | (true,false) => H
  | (true,true) => C

variable {C H : Type}

instance mainSourceFinite [Fintype C] [Fintype H] : ∀ i, Fintype (mainSource C H i)
  | (false,false) => inferInstanceAs (Fintype C)
  | (false,true) => inferInstanceAs (Fintype H)
  | (true,false) => inferInstanceAs (Fintype H)
  | (true,true) => inferInstanceAs (Fintype C)

def mainBasis (a : C) (k : H) : ∀ i, mainSource C H i
  | (false,false) => a
  | (false,true) => k
  | (true,false) => k
  | (true,true) => a

/-- The two identity wires join 00 to 11 and 01 to 10, respectively. -/
def mainWires [Fintype C] [Fintype H] (y : ∀ i, mainSource C H i) : ℂ :=
  ∑ a : C, ∑ k : H, if y = mainBasis a k then 1 else 0

def mainMaps (C : Type) (L : Bool → Matrix H H ℂ) :
    ∀ i, Matrix (correctionTarget C H i) (mainSource C H i) ℂ
  | (false,false) => Matrix.of (fun c a : C => wireEnd c a)
  | (false,true) => Matrix.of (fun h k : H => wireEnd h k)
  | (true,false) => Matrix.of (fun (b : Bool × H) (k : H) => L b.1 b.2 k)
  | (true,true) => Matrix.of (fun c a : C => wireEnd c a)

variable [Fintype C] [Fintype H]

theorem mainWires_contract (L : Bool → Matrix H H ℂ)
    (x : ∀ i, correctionTarget C H i) :
    contractSites (mainMaps C L) mainWires x =
      ∑ a : C, ∑ k : H, wireEnd (x (false,false)) a * wireEnd (x (true,true)) a *
        wireEnd (x (false,true)) k * L (x (true,false)).1 (x (true,false)).2 k := by
  unfold contractSites mainWires
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (mainBasis a k)]
  · simp [Fintype.prod_prod_type, mainMaps, mainBasis]
    change wireEnd (x (true,true)) a * L (x (true,false)).1 (x (true,false)).2 k *
      (wireEnd (x (false,true)) k * wireEnd (x (false,false)) a) = _
    ring
  · intro y _ hy
    simp [hy]
  · simp

theorem mainWire_restriction (C : Type) [Fintype C] (L : Bool → Matrix H H ℂ) :
    contractSites (mainMaps C L) mainWires = fun x =>
      wireEnd (x (true,true)) (x (false,false)) *
        L (x (true,false)).1 (x (true,false)).2 (x (false,true)) := by
  funext x
  rw [mainWires_contract]
  exact mainWire L _ _ _ _ _

end
end Q484.Spectral
