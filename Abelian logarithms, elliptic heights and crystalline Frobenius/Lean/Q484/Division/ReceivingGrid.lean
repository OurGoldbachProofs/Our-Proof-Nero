import Q484.Division.ReceivingBad
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Fin.CommRing
namespace Q484.Division
open Q484.Geometry Q484.Readout
noncomputable section

variable (I : Type) (N : ℕ) [NeZero N]

theorem fullGrid_addGroup : Nonempty (AddCommGroup (FullGrid I N)) :=
  ⟨inferInstance⟩

def gridTorsionEmbed : (Option I → I → ZMod N) ↪ FullGrid I N where
  toFun a := (0, a none, fun i => a (some i))
  inj' := by
    intro a b h
    funext j
    cases j with
    | none => exact congrArg (fun x : FullGrid I N => x.2.1) h
    | some i => exact congrArg (fun x : FullGrid I N => x.2.2 i) h

def orderedTorsionEmbed (k : ℕ) :
    (Fin k × Option I → I → ZMod N) ↪ (Fin k → FullGrid I N) where
  toFun a i := gridTorsionEmbed I N (fun j => a (i,j))
  inj' := by
    intro a b h
    funext j
    exact congrFun ((gridTorsionEmbed I N).injective (congrFun h j.1)) j.2

variable {I N}

theorem gridBlock_translate {G : Type} [AddCommGroup G] (Q : G)
    (label : (I → ZMod N) →+ G) (x : FullGrid I N) (a : Option I → I → ZMod N)
    (j : Option I) :
    gridBlock Q label (x + gridTorsionEmbed I N a) j = gridBlock Q label x j + label (a j) := by
  cases j with
  | none =>
    change (x.1 + 0).val • Q + label (x.2.1 + a none) =
      x.1.val • Q + label x.2.1 + label (a none)
    rw [add_zero, map_add, add_assoc]
  | some i => exact map_add label (x.2.2 i) (a (some i))

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    (Q : E.ambientPoints D) (label : (I → ZMod N) →+ E.ambientPoints D) (σ : D →ₐ[K] L)

theorem receiving_grid_translate (x : FullGrid I N) (a : Option I → I → ZMod N)
    (j : Option I) :
    E.project (Over.mk (fieldSpecMap K L))
      (receivingPoints E σ (gridBlock Q label (x + gridTorsionEmbed I N a) j)) =
    receivingTranslate E label σ (receivingPoints E σ (gridBlock Q label x j)) (a j) := by
  rw [gridBlock_translate, map_add]
  rfl

theorem receiving_ordered_translate {k : ℕ} (x : Fin k → FullGrid I N)
    (a : Fin k × Option I → I → ZMod N) (j : Fin k × Option I) :
    E.project (Over.mk (fieldSpecMap K L))
      (receivingPoints E σ (gridBlock Q label ((x + orderedTorsionEmbed I N k a) j.1) j.2)) =
    receivingTranslate E label σ (receivingPoints E σ (gridBlock Q label (x j.1) j.2)) (a j) :=
  receiving_grid_translate E Q label σ (x j.1) (fun i => a (j.1,i)) j.2

end
end Q484.Division
