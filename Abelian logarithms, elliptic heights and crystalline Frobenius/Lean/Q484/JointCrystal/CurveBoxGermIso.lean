import Q484.JointCrystal.CurveBoxGermMap
import Q484.JointCrystal.CurveBoxGermCoordinates

namespace Q484.JointCrystal
variable {A G H K : Type*} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
set_option maxHeartbeats 1500000

theorem curveBoxGermIso [Infinite A] (π : G →+ A) (κ : K →+ G) (b : G → K)
    (ρ : H →+ A) (j : K →+ H) (c : H → K) (m : A → A → K)
    (ki : Function.Injective κ) (sur : Function.Surjective π)
    (ker : ∀ x, π x = 0 ↔ ∃ t, κ t = x)
    (vert : ∀ x t, π x ≠ 0 → b (x+κ t) = b x+t)
    (gen : ∀ x y, π x ≠ 0 → π y ≠ 0 → π x ≠ π y → π x ≠ -π y →
      b (x+y) = b x+b y-m (π x) (π y))
    (ii : Function.Injective j) (onto : Function.Surjective ρ)
    (exactH : ∀ x, ρ x = 0 ↔ ∃ t, j t = x)
    (vertical : ∀ x t, ρ x ≠ 0 → c (x+j t) = c x+t)
    (law : ∀ x y, ρ x ≠ 0 → ρ y ≠ 0 → ρ x ≠ ρ y → ρ x ≠ -ρ y →
      c (x+y) = c x+c y-m (ρ x) (ρ y)) :
    ∃! e : G ≃+ H, (∀ x, ρ (e x) = π x) ∧ (∀ t, e (κ t) = j t) ∧
      (∀ x, π x ≠ 0 → c (e x) = b x) := by
  classical
  obtain ⟨u,ub,uk,uv,hu⟩ := curveBoxGermCoordinates π κ b ki sur ker vert
  obtain ⟨v,vc,vi,vv,hv⟩ := curveBoxGermCoordinates ρ j c ii onto exactH vertical
  let e := (Equiv.ofBijective _ hu).trans (Equiv.ofBijective _ hv).symm
  have pair (x : G) : (ρ (e x),v (e x)) = (π x,u x) :=
    (Equiv.ofBijective _ hv).apply_symm_apply (π x,u x)
  have ep (x : G) := (Prod.mk.inj (pair x)).1
  have ev (x : G) := (Prod.mk.inj (pair x)).2
  have ec (x : G) (hx : π x ≠ 0) : c (e x) = b x := by
    rw [← vc _ ((ep x).trans_ne hx),ev,ub _ hx]
  have ek (t : K) : e (κ t) = j t := by
    apply hv.1
    exact (pair _).trans (Prod.ext (((ker (κ t)).mpr ⟨t,rfl⟩).trans
      ((exactH (j t)).mpr ⟨t,rfl⟩).symm) ((uk t).trans (vi t).symm))
  have et (x : G) (t : K) : e (x+κ t) = e x + j t := by
    apply hv.1
    refine (pair _).trans (Prod.ext ?_ ?_)
    · change π (x+κ t) = ρ (e x+j t)
      rw [map_add,map_add,ep,(ker (κ t)).mpr ⟨t,rfl⟩,(exactH (j t)).mpr ⟨t,rfl⟩]
    · change u (x+κ t) = v (e x+j t)
      rw [uv,vv,ev]
  have eg (x y : G) (hx : π x ≠ 0) (hy : π y ≠ 0) (ne : π x ≠ π y)
      (op : π x ≠ -π y) : e (x+y) = e x + e y := by
    have nz : π (x+y) ≠ 0 := by rw [map_add]; exact fun h => op (eq_neg_of_add_eq_zero_left h)
    have eq : ρ (e x+e y) = π (x+y) := by rw [map_add,ep,ep,map_add]
    apply hv.1
    refine (pair _).trans (Prod.ext eq.symm ?_)
    change u (x+y) = v (e x+e y)
    rw [ub _ nz,vc _ (eq.trans_ne nz),gen _ _ hx hy ne op,
      law _ _ ((ep x).trans_ne hx) ((ep y).trans_ne hy)
        (by rw [ep,ep]; exact ne) (by rw [ep,ep]; exact op),ec _ hx,ec _ hy,ep,ep]
  have add : ∀ x y, e (x+y) = e x + e y := by
    exact curveBoxGermIsoAdd π κ j sur ker e ek et eg
  let E : G ≃+ H := { e with map_add' := add }
  refine ⟨E,⟨ep,ek,ec⟩,?_⟩
  rintro f ⟨fp,fk,fc⟩
  ext x
  change f x = e x
  by_cases hx : π x = 0
  · obtain ⟨t,rfl⟩ := (ker _).mp hx
    rw [fk,ek]
  apply hv.1
  refine Eq.trans ?_ (pair x).symm
  exact Prod.ext (fp x) ((vc _ ((fp x).trans_ne hx)).trans ((fc x hx).trans (ub x hx).symm))

end Q484.JointCrystal


