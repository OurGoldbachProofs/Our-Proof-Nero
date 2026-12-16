import Q484.Spectral.DirectSum
import Q484.Spectral.WireStep

namespace Q484.Spectral
noncomputable section
open scoped Classical

/- Four ordered sites, labelled 00, 01, 10, 11. -/
def correctionSource (C K : Type) : Bool × Bool → Type
  | (false,false) => C
  | (false,true) => C × K
  | (true,false) => K × C
  | (true,true) => C

def correctionTarget (C H : Type) : Bool × Bool → Type
  | (false,false) => C
  | (false,true) => H
  | (true,false) => Bool × H
  | (true,true) => C

variable {C H K : Type}

instance correctionSourceFinite [Fintype C] [Fintype K] :
    ∀ i, Fintype (correctionSource C K i)
  | (false,false) => inferInstanceAs (Fintype C)
  | (false,true) => inferInstanceAs (Fintype (C × K))
  | (true,false) => inferInstanceAs (Fintype (K × C))
  | (true,true) => inferInstanceAs (Fintype C)

def correctionBasis (a a' : C) (k : K) : ∀ i, correctionSource C K i
  | (false,false) => a
  | (false,true) => (a,k)
  | (true,false) => (k,a')
  | (true,true) => a'

/-- Product of three identity wires in the basis indexed by their labels. -/
def correctionWires [Fintype C] [Fintype K] (y : ∀ i, correctionSource C K i) : ℂ :=
  ∑ a : C, ∑ a' : C, ∑ k : K, if y = correctionBasis a a' k then 1 else 0

def correctionMaps (U : Bool → Matrix (C × H) K ℂ) (V : Matrix K (C × H) ℂ) :
    ∀ i, Matrix (correctionTarget C H i) (correctionSource C K i) ℂ
  | (false,false) => Matrix.of (fun c a : C => wireEnd c a)
  | (false,true) => Matrix.of (fun (h : H) (z : C × K) => V z.2 (z.1,h))
  | (true,false) => Matrix.of (fun (b : Bool × H) (z : K × C) => U b.1 (z.2,b.2) z.1)
  | (true,true) => Matrix.of (fun c a : C => wireEnd c a)

variable [Fintype C] [Fintype H]

omit [Fintype H] in
theorem correctionWires_contract [Fintype K]
    (U : Bool → Matrix (C × H) K ℂ) (V : Matrix K (C × H) ℂ)
    (x : ∀ i, correctionTarget C H i) :
    contractSites (correctionMaps U V) correctionWires x =
      ∑ a : C, ∑ a' : C, ∑ k : K,
        wireEnd (x (false,false)) a * wireEnd (x (true,true)) a' *
          U (x (true,false)).1 (a',(x (true,false)).2) k * V k (a,x (false,true)) := by
  unfold contractSites correctionWires
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (correctionBasis a a' k)]
  · simp [Fintype.prod_prod_type, correctionMaps, correctionBasis]
    change wireEnd (x (true,true)) a' * U (x (true,false)).1 (a',(x (true,false)).2) k *
      (V k (a,x (false,true)) * wireEnd (x (false,false)) a) = _
    ring
  · intro y _ hy
    simp [hy]
  · simp

theorem correctionWire_restriction (A B : Matrix (C × H) (C × H) ℂ) :
    ∃ (r : ℕ) (_ : r ≤ A.rank + B.rank)
      (M : ∀ i, Matrix (correctionTarget C H i) (correctionSource C (Fin r) i) ℂ),
      contractSites M correctionWires = fun x =>
        (if (x (true,false)).1 then A else B)
          (x (true,true),(x (true,false)).2) (x (false,false),x (false,true)) := by
  obtain ⟨r, hr, U, V, h⟩ := correctionWire A B
  refine ⟨r, hr, correctionMaps U V, ?_⟩
  funext x
  rw [correctionWires_contract]
  exact h _ _ _ _ _

end
end Q484.Spectral
