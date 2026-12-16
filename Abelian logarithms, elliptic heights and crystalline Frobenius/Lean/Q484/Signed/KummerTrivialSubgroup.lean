import Q484.Signed.KummerPlaces
import Q484.Signed.Restriction

namespace Q484.Signed

variable {G E ι : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (res : ∀ v, D v →* G) (inc : ∀ v, E →+ L v)

def kummerTrivialSubgroup : AddSubgroup (G → E) where
  carrier := {c | kummerLocallyTrivial res inc c}
  zero_mem' := fun v => ⟨0, fun g => by simp⟩
  add_mem' := by
    intro a b ha hb v
    obtain ⟨x,hx⟩ := ha v
    obtain ⟨y,hy⟩ := hb v
    refine ⟨x+y, fun g => ?_⟩
    rw [Pi.add_apply, map_add, hx, hy, smul_add]
    abel
  neg_mem' := by
    intro a ha v
    obtain ⟨x,hx⟩ := ha v
    refine ⟨-x, fun g => ?_⟩
    rw [Pi.neg_apply, map_neg, hx, smul_neg]
    abel

@[simp] theorem mem_kummerTrivialSubgroup (c : G → E) :
    c ∈ kummerTrivialSubgroup res inc ↔ kummerLocallyTrivial res inc c := Iff.rfl

theorem signedCoboundary_le_kummerTrivialSubgroup
    (equiv : ∀ v (g : D v) x, inc v (res v g • x) = g • inc v x) :
    (signedCoboundary G E).range ≤ kummerTrivialSubgroup res inc := by
  rintro _ ⟨x,rfl⟩
  exact kummerLocallyTrivial_division res inc equiv _ x (fun _ => rfl)

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M] (tors : M →+ E)

def kummerTorsTrivialSubgroup : AddSubgroup (G → M) :=
  (kummerTrivialSubgroup res inc).comap
    { toFun := fun c g => tors (c g)
      map_zero' := funext fun _ => tors.map_zero
      map_add' := fun a b => funext fun g => tors.map_add (a g) (b g) }

@[simp] theorem mem_kummerTorsTrivialSubgroup (c : G → M) :
    c ∈ kummerTorsTrivialSubgroup res inc tors ↔
      kummerLocallyTrivial res inc (fun g => tors (c g)) := Iff.rfl

theorem signedCoboundary_le_kummerTorsTrivialSubgroup
    (equiv : ∀ v (g : D v) x, inc v (res v g • x) = g • inc v x)
    (ht : ∀ (g : G) m, tors (g • m) = g • tors m) :
    (signedCoboundary G M).range ≤ kummerTorsTrivialSubgroup res inc tors := by
  rintro _ ⟨x,rfl⟩
  rw [mem_kummerTorsTrivialSubgroup]
  apply kummerLocallyTrivial_division res inc equiv _ (tors x)
  intro g
  change tors (g • x - x) = _
  rw [map_sub, ht]

end Q484.Signed
