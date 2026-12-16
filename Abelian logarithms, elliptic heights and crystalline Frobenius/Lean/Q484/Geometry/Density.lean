import Q484.Geometry.Closure
import Q484.Geometry.Component
import Q484.Geometry.Row
import Q484.Geometry.Detector
import Q484.Rank.Dense

namespace Q484.Geometry
open TopologicalSpace

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

theorem subgroup_translate (H : AddSubgroup G)
    (tr : ∀ a : G, Continuous (fun x : G => a + x)) (a : H) :
    Continuous (fun x : H => a + x) :=
  ((tr a).comp continuous_subtype_val).subtype_mk (fun x => H.add_mem a.property x.property)

theorem subgroup_invert (H : AddSubgroup G)
    (inv : Continuous (fun x : G => -x)) :
    Continuous (fun x : H => -x) :=
  (inv.comp continuous_subtype_val).subtype_mk (fun x => H.neg_mem x.property)

def componentIn (H : AddSubgroup G)
    (tr : ∀ a : G, Continuous (fun x : G => a + x))
    (inv : Continuous (fun x : G => -x)) : AddSubgroup G :=
  (identityComponentSubgroup (subgroup_translate H tr) (subgroup_invert H inv)).map H.subtype

/-- The topology on the whole power is given separately. The Zariski
topology on a variety product need not be the product topology. -/
theorem dense_of_independent
    {ι P D V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup P]
    [DivisionRing D] [CharZero D] [AddCommGroup V] [Module D V]
    [TopologicalSpace (ι → P)] [NoetherianSpace (ι → P)]
    (tr : ∀ a : ι → P, Continuous (fun x : ι → P => a + x))
    (inv : Continuous (fun x : ι → P => -x)) (x : ι → P)
    (r : P →+ V) (hi : LinearIndependent D (fun i => r (x i)))
    (maps : AddSubgroup ((ι → P) →+ P))
    (hproj : ∀ i, detectorProjection i ∈ maps)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : P => n • z))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z, r (rowComponent f i z) = d • r z)
    (hsplit : let B := componentIn (pointClosure (AddSubgroup.zmultiples x) tr inv) tr inv
              B ≠ ⊤ → ∃ (n : ℕ) (e : (ι → P) →+ (ι → P)), 0 < n ∧
                (∀ i, (detectorProjection i).comp e ∈ maps) ∧
                (∀ y, e y ∈ B) ∧ (∀ y ∈ B, e y = n • y)) :
    Dense (AddSubgroup.zmultiples x : Set (ι → P)) := by
  let H := pointClosure (AddSubgroup.zmultiples x) tr inv
  let K := identityComponentSubgroup (subgroup_translate H tr) (subgroup_invert H inv)
  let B := componentIn H tr inv
  have : NoetherianSpace H := Topology.IsInducing.noetherianSpace (i := H.subtype) ⟨rfl⟩
  have : Finite (H ⧸ K) :=
    finite_identityComponent_quotient (subgroup_translate H tr) (subgroup_invert H inv)
  have hx : x ∈ H := subset_closure (AddSubgroup.mem_zmultiples x)
  have hker : ∀ y : H, QuotientAddGroup.mk' K y = 0 → (y : ι → P) ∈ B := by
    intro y hy
    have hy0 : (QuotientAddGroup.mk y : H ⧸ K) = QuotientAddGroup.mk (0 : H) := by
      change QuotientAddGroup.mk' K y = QuotientAddGroup.mk' K 0
      rw [hy, map_zero]
    exact ⟨y, by simpa using QuotientAddGroup.eq_iff_sub_mem.mp hy0, rfl⟩
  have hB := Q484.Rank.component_eq_top_of_detector (⟨x, hx⟩ : H)
    (QuotientAddGroup.mk' K) hker r hi (maps : Set ((ι → P) →+ P))
    (detector_of_quasiProjection B maps hproj hsurj hsplit)
    (row_of_components r _ components)
  apply (pointClosure_eq_top_iff _ tr inv).mp
  have hle : B ≤ H := by
    rintro y ⟨z, _, rfl⟩
    exact z.property
  exact top_unique (hB ▸ hle)

end Q484.Geometry



