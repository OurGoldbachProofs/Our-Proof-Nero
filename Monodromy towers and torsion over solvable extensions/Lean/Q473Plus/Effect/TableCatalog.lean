import Q473Plus.Effect.TableTransfer

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport BasisCertificate Overlattices FiniteReduction
variable {R : Type*} [Ring R] {k a : ℕ} [NeZero a]

def zeroAction (k a : ℕ) : Unit → (Fin k → ZMod a) → (Fin k → ZMod a) :=
  fun _ => FiniteReduction.action a (0 : Matrix (Fin k) (Fin k) ℤ)

def integralCatalog (a : ℕ) [NeZero a] (d : ℕ) (U : ProductTable k) :
    Finset (ProductTable k) :=
  (candidates (zeroAction k a)).attach.image fun t =>
    let h := candidate_subgroup (zeroAction k a) t
    transferred a d U (search t.val h).1 (search t.val h).2

def wholeBasis (E : R ≃+ (Fin k → ℤ)) : ideal (1 : R) ≃+ (Fin k → ℤ) where
  toFun x := E x.val
  invFun z := ⟨E.symm z,one_mul _⟩
  left_inv x := Subtype.ext (E.symm_apply_apply x.val)
  right_inv z := E.apply_symm_apply z
  map_add' x y := E.map_add x.val y.val

theorem integral_cover (j : R →+ (Fin k → ℤ)) (inj : Function.Injective j)
    (contains : ∀ z, a • z ∈ j.range)
    (U : ProductTable k) (d : ℕ) (hd : 0 < d)
    (mul : ∀ x y, productVector U (j x) (j y) = d • j (x*y)) :
    ∃ D : Coordinates (1 : R) k, regularCoefficients D ∈ integralCatalog a d U := by
  obtain ⟨s,hs,eq⟩ := FiniteReduction.enumerate a (AddEquiv.refl (Fin k → ℤ))
    (fun _ : Unit => fun _ => 0) (fun _ => 0) (by intros; simp)
    j.range contains (fun _ _ _ => j.range.zero_mem)
  have h : s ∈ candidates (zeroAction k a) := by
    exact hs
  let t : ↥(candidates (zeroAction k a)) := ⟨s,h⟩
  have im (z) : reduce a (AddEquiv.refl _) z ∈ t.val ↔ ∃ x, j x = z := by
    change z ∈ (subgroup _ _ hs).comap (reduce a (AddEquiv.refl _)) ↔ z ∈ j.range
    rw [eq]
  have valid := search_valid t.val (candidate_subgroup (zeroAction k a) t)
  obtain ⟨E,hE⟩ := new_basis valid j inj im
  let D := CornerTransport.coordinates (wholeBasis E) (one_mul (1 : R))
  refine ⟨D,Finset.mem_image.mpr ⟨t,Finset.mem_attach _ _,?_⟩⟩
  apply transfer_eq D j U d hd mul _ _ valid.2.1
  intro x
  change _ *ᵥ E (1 * x) = j x
  rw [one_mul,hE]

end Q473Plus.Effect.RankTables

