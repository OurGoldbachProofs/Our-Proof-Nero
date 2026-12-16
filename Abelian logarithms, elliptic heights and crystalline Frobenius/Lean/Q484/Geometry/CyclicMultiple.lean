import Q484.Geometry.Closure
import Q484.Geometry.Statement
import Q484.Geometry.PointsConnected

namespace Q484.Geometry

/-- Each coset of the closure is closed by separate continuity. A finite
cover by such cosets makes the identity coset open as well. -/
theorem dense_nsmul_connected {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ConnectedSpace G] (tr : ∀ a : G, Continuous (fun y => a + y))
    (inv : Continuous (fun y : G => -y)) {x : G}
    (hx : Dense (AddSubgroup.zmultiples x : Set G)) {m : ℕ} (hm : 0 < m) :
    Dense (AddSubgroup.zmultiples (m • x) : Set G) := by
  let H := pointClosure (AddSubgroup.zmultiples (m • x)) tr inv
  have hc : IsClosed (H : Set G) := isClosed_closure
  let C : Fin m → Set G := fun i => {y | -(i.val • x) + y ∈ H}
  have hC : ∀ i, IsClosed (C i) := fun i => hc.preimage (tr (-(i.val • x)))
  have cover : ∀ y : G, y ∈ ⋃ i, C i := by
    intro y
    refine closure_minimal ?_ (isClosed_iUnion_of_finite hC) (hx y)
    intro z hz
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    have hp : (0 : ℤ) < m := by exact_mod_cast hm
    let i : Fin m := ⟨(k % (m : ℤ)).toNat, by
      have := Int.emod_lt_of_pos k hp
      omega⟩
    have hi : (i.val : ℤ) = k % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k hp.ne')
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change -(i.val • x) + k • x ∈ H
    apply subset_closure (s := (AddSubgroup.zmultiples (m • x) : Set G))
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨k / (m : ℤ), ?_⟩
    have hcast (a : ℕ) : a • x = (a : ℤ) • x := by simp
    have he : (k / (m : ℤ)) * (m : ℤ) = -(k % (m : ℤ)) + k := by
      rw [mul_comm, Int.emod_def]
      abel
    rw [hcast m, hcast i.val, hi, ← mul_smul, he, add_smul, neg_smul]
  have hopen : IsOpen (H : Set G) := by
    apply isClosed_compl_iff.mp
    let J := {i : Fin m // i.val • x ∉ H}
    have he : (H : Set G)ᶜ = ⋃ j : J, C j.val := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover y)
        change -(i.val • x) + y ∈ H at hi
        refine Set.mem_iUnion.mpr ⟨⟨i, ?_⟩, hi⟩
        intro h
        exact hy (by simpa using H.add_mem h hi)
      · intro hy
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        change -(j.val.val • x) + y ∈ H at hj
        intro h
        apply j.property
        have he : j.val.val • x = y - (-(j.val.val • x) + y) := by abel
        rw [he]
        exact H.sub_mem h hj
    rw [he]
    exact isClosed_iUnion_of_finite (fun j : J => hC j.val)
  have hall := (show IsClopen (H : Set G) from ⟨hc, hopen⟩).eq_univ ⟨0, H.zero_mem⟩
  intro y
  change y ∈ (H : Set G)
  rw [hall]
  exact Set.mem_univ y

open scoped CategoryTheory.MonObj

set_option maxHeartbeats 700000 in
/-- No isogeny or finite flatness theorem is used here. -/
theorem AbelianVariety.cyclicDense_nsmul {K : Type} [Field K] [IsAlgClosed K]
    (A : AbelianVariety K) {x : A.points} (hx : A.cyclicDense x)
    {m : ℕ} (hm : 0 < m) : A.cyclicDense (m • x) := by
  let : TopologicalSpace A.points := schemePointZariski A.variety
  let : ConnectedSpace A.points := A.points_connected
  exact dense_nsmul_connected (G := A.points) (x := x)
    (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety) hx hm

end Q484.Geometry
