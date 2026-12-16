import Q484.Height.MarkedBasis
import Q484.Height.MarkedKummer
import Q484.Height.ReducedCoordinates
import Q484.Height.MarkedRestrict
import Q484.Upper.Dual

namespace Q484.Height
open Q484.Crystal Q484.Stopping Q484.Upper

variable {E A G Γ I : Type} [AddCommGroup E] [AddCommGroup A]
  [Group G] [Group Γ] [DistribMulAction G E] [DistribMulAction Γ A]
  [LinearOrder I] {p N : ℕ}

def columnDivision (h : p ∣ N) (j : E →+ A) (P : E) (R : A) (hr : j P = R) :
    MarkedDivision N P → MarkedDivision p R := by
  subst R
  exact fun z => markedBaseChange p j P
    (reduceMarked p (N / p) P ((Nat.mul_div_cancel' h).symm ▸ z))

theorem columnDivision_action (h : p ∣ N) (j : E →+ A) (P : E) (R : A) (hr : j P = R)
    (fixed : ∀ g : G, g • P = P) (base : ∀ g : Γ, g • R = R)
    (g : G) (γ : Γ) (comm : ∀ y, j (g • y) = γ • j y) (z : MarkedDivision N P) :
    columnDivision h j P R hr (markedTranslate N P fixed g z) =
      markedTranslate p R base γ (columnDivision h j P R hr z) := by
  subst R
  have hr' (m : ℕ) (hm : N = p*m) :
      markedBaseChange p j P (reduceMarked p m P
        (hm ▸ markedTranslate N P fixed g z)) =
      markedTranslate p (j P) base γ
        (markedBaseChange p j P (reduceMarked p m P (hm ▸ z))) := by
    subst N
    rw [reduceMarked_action, markedBaseChange_action p j P g γ fixed base comm]
  exact hr' (N / p) (Nat.mul_div_cancel' h).symm

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  [Fact p.Prime]

theorem column_reduction (h : p ∣ N) (σ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (n : ℤ) (hn : (n : ZMod p) ≠ 0) (j : E →+ A) (P : E) (R : A) (hr : j P = R)
    (fixed : ∀ g : G, g • P = P) (base : ∀ g : Γ, g • R = R)
    (restrict : Γ → G) (comm : ∀ γ y, j (restrict γ • y) = γ • j y)
    (basis : MarkedDivision p R ≃ MOneCoords I (ZMod p))
    (encode : (Col I (PairIndex I) → ZMod N) → MarkedDivision N P)
    (act : ∀ γ x, encode (σ (restrict γ) x) =
      markedTranslate N P fixed (restrict γ) (encode x))
    (coords : ∀ x, basis (columnDivision h j P R hr (encode x)) =
      (splitPureCopies I (ZMod p) (unscaleMark (n : ZMod p) (residueMap _ h x))).1)
    (pure : ∀ γ x,
      (splitPureCopies I (ZMod p) (residueMap _ h (σ (restrict γ) x))).2 =
        (splitPureCopies I (ZMod p) (residueMap _ h x)).2)
    (γ : Γ) (x : Col I (PairIndex I) → ZMod p) :
    reduceRepresentation h σ (restrict γ) x =
      markRescale (n : ZMod p) (withPureCopies (markedInBasis p R base basis) γ
        (unscaleMark (n : ZMod p) x)) := by
  obtain ⟨w,rfl⟩ := residueMap_surjective _ h x
  change reduceAut h (σ (restrict γ)) (residueMap _ h w) = _
  rw [reduceAut_apply]
  let F := splitPureCopies I (ZMod p)
  let U := fun v => unscaleMark (n : ZMod p) (residueMap (Col I (PairIndex I)) h v)
  have he : withPureCopies (markedInBasis p R base basis) γ (U w) = U (σ (restrict γ) w) := by
    apply F.injective
    change F (F.symm (basis (markedTranslate p R base γ (basis.symm (F (U w)).1)),
      (F (U w)).2)) = F (U (σ (restrict γ) w))
    rw [F.apply_symm_apply]
    apply Prod.ext
    · change basis (markedTranslate p R base γ (basis.symm (F (U w)).1)) =
        (F (U (σ (restrict γ) w))).1
      have hc (v) : basis (columnDivision h j P R hr (encode v)) = (F (U v)).1 := coords v
      rw [← hc, ← hc, basis.symm_apply_apply, act,
        columnDivision_action h j P R hr fixed base _ _ (comm γ)]
    · exact (pure γ w).symm
  exact ((congrArg (markRescale (n : ZMod p)) he).trans
    (rescale_unscale _ hn (residueMap _ h (σ (restrict γ) w)))).symm

def columnTorsion (h : p ∣ N) (j : E →+ A) (z : killedBy N E) : killedBy p A :=
  ⟨(N / p) • j z.val, by
    change p • (N / p) • j z.val = 0
    rw [← mul_smul, Nat.mul_div_cancel' h, ← map_nsmul, show N • z.val = 0 from z.property,
      map_zero]⟩

theorem columnDivision_coordinates (h : p ∣ N) (j : E →+ A) (P : E) (R : A) (hr : j P = R)
    (Q : E) (q : A) (hQ : N • Q = P) (hq : p • q = R) (hc : (N / p) • j Q = q)
    (z : MarkedDivision N P) :
    markedCoordinates p R q hq (columnDivision h j P R hr z) =
      (ZMod.castHom h (ZMod p) (markedCoordinates N P Q hQ z).1,
        columnTorsion h j (markedCoordinates N P Q hQ z).2) := by
  subst R
  suffices aux : ∀ (m : ℕ) (he : N = p*m), m • j Q = q →
      markedCoordinates p (j P) q hq
        (markedBaseChange p j P (reduceMarked p m P (he ▸ z))) =
      (ZMod.castHom h (ZMod p) (markedCoordinates N P Q hQ z).1,
       (⟨m • j (markedCoordinates N P Q hQ z).2.val, by
          change p • m • j (markedCoordinates N P Q hQ z).2.val = 0
          rw [← mul_smul, ← he, ← map_nsmul,
            show N • (markedCoordinates N P Q hQ z).2.val = 0 from
              (markedCoordinates N P Q hQ z).2.property, map_zero]⟩ : killedBy p A)) by
    exact aux (N / p) (Nat.mul_div_cancel' h).symm hc
  clear hc
  intro m he hc
  subst N
  refine Quotient.inductionOn z ?_
  intro a
  apply Prod.ext
  · change (a.1 : ZMod p) = ZMod.castHom h (ZMod p) (a.1 : ZMod (p*m))
    rw [map_intCast]
  · apply Subtype.ext
    change j (m • a.2.val) - a.1 • q = m • j (a.2.val - a.1 • Q)
    rw [map_nsmul,map_sub,map_zsmul,smul_sub,smul_comm m a.1,hc]

noncomputable def columnEncode (n : ℤ) (P Q : E) (hQ : N • Q = P)
    (b : killedBy N E ≃+ TorsionCoords I N) (x : Col I (PairIndex I) → ZMod N) :
    MarkedDivision N P :=
  (markedCoordinates N P Q hQ).symm (x .scalar, b.symm
    (fun i => (-(n : ZMod N) * x (.log i 0), -(n : ZMod N) * x (.log i 1)),
     fun a => -(n : ZMod N) * x (.center a)))

theorem columnEncode_coordinates (h : p ∣ N) (n : ℤ) (j : E →+ A) (P : E) (R : A)
    (hr : j P = R) (Q : E) (q : A) (hQ : N • Q = P) (hq : p • q = R)
    (hc : (N / p) • j Q = q)
    (b : killedBy N E ≃+ TorsionCoords I N) (d : killedBy p A ≃+ TorsionCoords I p)
    (hd : ∀ z, d (columnTorsion h j z) =
      (fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2),
       fun a => ZMod.castHom h (ZMod p) ((b z).2 a)))
    (x : Col I (PairIndex I) → ZMod N) :
    mOneBasis p R q hq d (columnDivision h j P R hr (columnEncode n P Q hQ b x)) =
      (splitPureCopies I (ZMod p) (unscaleMark (n : ZMod p) (residueMap _ h x))).1 := by
  unfold mOneBasis columnEncode
  rw [Equiv.trans_apply, columnDivision_coordinates h j P R hr Q q hQ hq hc,
    Equiv.apply_symm_apply]
  change (ZMod.castHom h (ZMod p) (x .scalar), d (columnTorsion h j (b.symm
    (fun i => (-(n : ZMod N) * x (.log i 0), -(n : ZMod N) * x (.log i 1)),
     fun a => -(n : ZMod N) * x (.center a))))) = _
  rw [hd, AddEquiv.apply_symm_apply]
  simp only [map_mul, map_neg, map_intCast]
  rfl

end Q484.Height
