import HistoryRootHit

namespace E949.External
open E949.Restriction E949.Restriction.Padding E949.Ranked
open scoped Classical

variable {ι α : Type} [LinearOrder α] [OrderBot α]
    {K : Data ι α} {P Q : Piece ι} {J : Set ι} {R : Finset ι}
    {x y : ι → ℚ} {f : ↥P.coords → ↥Q.coords}
    {send : (↥P.coords → ℚ) → (↥Q.coords → ℚ)}

def RootDanger (K : Data ι α) (P : Piece ι) (x : ι → ℚ)
    (J : Set ι) (R : Finset ι) : Prop :=
  ∃ (j : ↥P.coords) (U : Set (↥P.coords → ℚ)), j.val ∉ J ∧
    Danger (frame K P) (pull Subtype.val x) j U ∧
    (∀ u ∈ U, ∀ i : ↥P.coords, u i ≠ 0 → i.val ∈ R)

theorem RootDanger.leaf (d : RootDanger K P x J R) : (P.coords \ J).Nonempty := by
  obtain ⟨j,_,hj,_⟩ := d
  exact ⟨j.val,j.property,hj⟩

theorem RootDanger.hit (d : RootDanger K P x J R) (m : Mirror K P Q f send)
    (p : Valid K P) (q : Valid K Q) (common : P.coords ∩ Q.coords = J)
    (clear : Clear K P Q) (tall : Tall K P Q)
    (same : ∀ i : ↥P.coords, K.ht i.val = K.ht (f i).val)
    (hx : Supported P.coords x) (hy : Supported Q.coords y)
    (correspond : send (pull Subtype.val x) = pull Subtype.val y)
    (leafHigh : ∀ i ∈ P.coords \ J, rank K.ht K.pair R < K.ht i) :
    ∃ T, Valid K T ∧ Extends T P ∧ Extends T Q ∧ x+y ∈ T.spectrum := by
  obtain ⟨j,U,hj,danger,supp⟩ := d
  have priv : j.val ∉ Q.coords := fun h => hj (by rw [← common]; exact ⟨j.property,h⟩)
  refine m.root_hit p q clear tall same hx hy correspond priv danger supp ?_
  intro i hi
  exact leafHigh i ⟨hi.1,fun h => hi.2 ((show i ∈ P.coords ∩ Q.coords by rwa [common]).2)⟩

#print axioms RootDanger.hit
end E949.External
