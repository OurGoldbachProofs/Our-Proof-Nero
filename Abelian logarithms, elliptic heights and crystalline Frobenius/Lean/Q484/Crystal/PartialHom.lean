import Q484.Crystal.GraphEquality

namespace Q484.Crystal
open Filter

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Infinite G]

omit [Infinite G] in
private theorem partial_shift {U : Set G} (hu : Uᶜ.Finite) (x : G) :
    ∀ᶠ t in cofinite, x + t ∈ U := by
  change Set.Finite {t : G | ¬ x + t ∈ U}
  exact hu.preimage ((show Set.InjOn (fun t : G => x + t) Set.univ from
    fun _ _ _ _ h => add_left_cancel h).mono (Set.subset_univ _))

theorem partial_hom_extension (U : Set G) (hu : Uᶜ.Finite) (f : G → H)
    (hf : ∀ x y, x ∈ U → y ∈ U → x+y ∈ U → f (x+y) = f x + f y) :
    ∃! F : G →+ H, ∀ x ∈ U, F x = f x := by
  have base : ∀ᶠ t in cofinite, t ∈ U := hu
  have choice : ∀ x : G, ∃ y, y ∈ U ∧ x+y ∈ U :=
    fun x => (base.and (partial_shift hu x)).exists
  choose y hy hyx using choice
  let D := fun x => f (x+y x) - f (y x)
  have diff : ∀ x z, z ∈ U → x+z ∈ U → D x = f (x+z) - f z := by
    intro x z hz hxz
    obtain ⟨t, ht, hxt, hyt, hzt⟩ := (base.and ((partial_shift hu x).and
      ((partial_shift hu (x+y x)).and (partial_shift hu (x+z))))).exists
    have aux : ∀ w, w ∈ U → x+w ∈ U → x+w+t ∈ U →
        f (x+w) - f w = f (x+t) - f t := by
      intro w hw hxw hxwt
      have he : x+w+t = x+t+w := by abel
      have h1 := hf (x+w) t hxw ht hxwt
      rw [he, hf (x+t) w hxt hw (he ▸ hxwt)] at h1
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [← h1]
    exact (aux (y x) (hy x) (hyx x) hyt).trans (aux z hz hxz hzt).symm
  let F : G →+ H := {
    toFun := D
    map_zero' := by simp [D]
    map_add' := by
      intro x z
      obtain ⟨t, ht, hzt, hxzt⟩ := (base.and
        ((partial_shift hu z).and (partial_shift hu (x+z)))).exists
      rw [diff (x+z) t ht hxzt, diff x (z+t) hzt (by rwa [← add_assoc]),
        diff z t ht hzt, add_assoc]
      abel }
  have he : ∀ x ∈ U, F x = f x := by
    intro x hx
    change f (x+y x) - f (y x) = f x
    rw [hf x (y x) hx (hy x) (hyx x), add_sub_cancel_right]
  refine ⟨F, he, ?_⟩
  intro g hg
  ext x
  change g x = f (x+y x) - f (y x)
  rw [← hg _ (hyx x), ← hg _ (hy x), map_add, add_sub_cancel_right]

theorem partial_hom_cofinite (U : Set G) (hu : Uᶜ.Finite) (f : G → H)
    (hf : ∀ x ∈ U, ∀ᶠ y in cofinite, f (x+y) = f x + f y) :
    ∃! F : G →+ H, ∀ x ∈ U, F x = f x := by
  apply partial_hom_extension U hu f
  intro x y hx hy hxy
  have hs : ∀ᶠ t in cofinite, f (x+(y+t)) = f x + f (y+t) :=
    partial_shift (U := {z | f (x+z) = f x + f z}) (hf x hx) y
  obtain ⟨t, h1, h2, h3⟩ := ((hf (x+y) hxy).and ((hf y hy).and hs)).exists
  rw [add_assoc, h3, h2, ← add_assoc] at h1
  exact add_right_cancel h1.symm

open MvPolynomial

theorem affine_partial_extension {k : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [Infinite k] (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (Q : Bool → MvPolynomial Bool k)
    (nz : ∀ i, ∃ z ∈ affineOpen E, eval (affineCoords E z) (Q i) ≠ 0)
    (f : E.Point → H)
    (hf : ∀ x y, (∀ z ∈ ({x,y,x+y} : Set E.Point), z ∈ affineOpen E ∧
      ∀ i, eval (affineCoords E z) (Q i) ≠ 0) → f (x+y) = f x + f y) :
    ∃! F : E.Point →+ H, ∀ z, (z ∈ affineOpen E ∧
      ∀ i, eval (affineCoords E z) (Q i) ≠ 0) → F z = f z := by
  let : Infinite E.Point := infinite_affine_points E
  let U := {z | z ∈ affineOpen E ∧ ∀ i, eval (affineCoords E z) (Q i) ≠ 0}
  apply partial_hom_extension U (affine_good_domain E Q nz) f
  intro x y hx hy hxy
  apply hf
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hxy

end Q484.Crystal
