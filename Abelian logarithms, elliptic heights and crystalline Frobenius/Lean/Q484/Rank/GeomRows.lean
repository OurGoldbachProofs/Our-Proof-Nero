import Q484.Rank.CanonicalRows
import Q484.Rank.ProjectionOrbit

namespace Q484.Rank
open Q484.Geometry

variable {P G : Type*} [AddCommGroup P] [Group G] [DistribMulAction G P]
    (I : Type*) [DecidableEq I] (S : AddSubgroup (AddMonoid.End P))

def geomRows : AddSubgroup ((I → P) →+ P) where
  carrier := {f | ∀ i, rowComponent f i ∈ S}
  zero_mem' := by
    intro i
    have h : rowComponent (0 : (I → P) →+ P) i = 0 := by ext; rfl
    rw [h]
    exact S.zero_mem
  add_mem' := by
    intro f g hf hg i
    have h : rowComponent (f + g) i = rowComponent f i + rowComponent g i := by ext; rfl
    rw [h]
    exact S.add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    have h : rowComponent (-f) i = -rowComponent f i := by ext; rfl
    rw [h]
    exact S.neg_mem (hf i)

theorem geomRows_subring (T : Subring (AddMonoid.End P)) :
    geomRows I T.toAddSubgroup = rowsOver I T := by
  ext f
  rfl

theorem conjugateAdd_component (σ : G) (f : (I → P) →+ P) (i : I) :
    rowComponent (conjugateAdd σ f) i = conjugateAdd σ (rowComponent f i) := by
  apply AddMonoidHom.ext
  intro x
  change σ • f (σ⁻¹ • (fun j => if i = j then x else 0)) =
    σ • f (fun j => if i = j then σ⁻¹ • x else 0)
  apply congrArg (fun y => σ • f y)
  funext j
  by_cases h : i = j <;> simp [h]

theorem geomRows_stable (hs : ∀ σ : G, ∀ u ∈ S, conjugateAdd σ u ∈ S) :
    ∀ σ : G, ∀ f ∈ geomRows I S, conjugateAdd σ f ∈ geomRows I S := by
  intro σ f hf i
  rw [conjugateAdd_component]
  exact hs σ _ (hf i)

theorem geomRows_finite [Finite I]
    (ho : ∀ u ∈ S, (Set.range (fun σ : G => conjugateAdd σ u)).Finite) :
    ∀ f ∈ geomRows I S, (Set.range (fun σ : G => conjugateAdd σ f)).Finite := by
  intro f hf
  let _ := Fintype.ofFinite I
  let R (i : I) := Set.range (fun σ : G => conjugateAdd σ (rowComponent f i))
  let _ : ∀ i, Finite (R i) := fun i => (ho _ (hf i)).to_subtype
  let components : Set.range (fun σ : G => conjugateAdd σ f) → ∀ i, R i :=
    fun g i => ⟨rowComponent g.val i, by
      obtain ⟨σ, hσ⟩ := g.property
      rw [← hσ, conjugateAdd_component]
      exact ⟨σ, rfl⟩⟩
  apply Finite.of_injective components
  intro g k he
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  rw [row_expansion g.val x, row_expansion k.val x]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun r : R i => r.val (x i)) (congrFun he i)

end Q484.Rank
