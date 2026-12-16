import Q484.CrystalFull.TransportPathHomotopy
import Q484.CrystalFull.TransportRepresentatives
import Q484.CrystalFull.TransportTop

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {L M J : Type*} (P : TraceCechBasis R B C T)
  (Q : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
  (δ : Derivation R T T)
local notation "l" => KaehlerDifferential.map R R B T
local notation "r" => KaehlerDifferential.map R R C T
set_option maxHeartbeats 5000000

theorem transport_raw_top {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    (real : Q.realized g N) (ex : ∀ t, P.transportResidue (δ t) = 0)
    (span : ∀ x : T, δ x • l P.ω.val.1.1 = D R T x) :
    transportRawPair P δ (Q.cycles i j P.ω) (Q.cycles i j P.η) =
      transportTopMap P δ Q i P.ω.val.1.1 P.η.val.2 := by
  obtain ⟨K,h,pos,hn,eq,pd,⟨A⟩⟩ := real.2.2
  have hc (x : T) (hx : x ∈ K) : compatiblePD R h x :=
    compatiblePD_base h pd (by rw [← eq]; exact hx)
  have reg : l P.ω.val.1.1 - r P.ω.val.1.2 - D R T P.ω.val.2 = 0 := P.ω.property
  rw [P.regular,map_zero,sub_zero] at reg
  have gen (a : Ω[T⁄R]) : ∃ b : T, b • l P.ω.val.1.1 = a := by
    refine ⟨δ.liftKaehlerDifferential a,?_⟩
    refine kahler_add_ext (((LinearMap.toSpanSingleton T (Ω[T⁄R]) (l P.ω.val.1.1)).comp
      δ.liftKaehlerDifferential).restrictScalars R) LinearMap.id ?_ a
    intro x y
    change δ.liftKaehlerDifferential (x • D R T y) • l P.ω.val.1.1 = x • D R T y
    rw [map_smul,δ.liftKaehlerDifferential_comp_D,smul_eq_mul,mul_smul,span]
  obtain ⟨x,hx⟩ := transport_path_homotopy δ A (Q.l i) (Q.r j) hc _ gen
    (l P.ω.val.1.1) (r P.η.val.1.2)
  have mult (c : T) (w : Ω[T⁄R]) :
      Q.both.pull (Q.l i) (c • w) =
        Q.both.f (Q.l i) c • Q.both.pull (Q.l i) w := by
    obtain ⟨F,hF,mF⟩ := transport_path_direction (Q.both.f (Q.l i)) δ
    have read (a : Ω[T⁄R]) : δ.liftKaehlerDifferential (Q.both.pull (Q.l i) a) = F a := by
      refine kahler_add_ext ((δ.liftKaehlerDifferential.restrictScalars R).comp
        (Q.both.pull (Q.l i))) F ?_ a
      intro y z
      change δ.liftKaehlerDifferential (Q.both.pull (Q.l i) (y • D R T z)) = F (y • D R T z)
      rw [A.pair,← A.ef,map_smul δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D,smul_eq_mul,hF]
    have back (a : Ω[T⁄R]) : δ.liftKaehlerDifferential a • l P.ω.val.1.1 = a := by
      refine kahler_add_ext (((LinearMap.toSpanSingleton T (Ω[T⁄R]) (l P.ω.val.1.1)).comp
        δ.liftKaehlerDifferential).restrictScalars R) LinearMap.id ?_ a
      intro y z
      change δ.liftKaehlerDifferential (y • D R T z) • l P.ω.val.1.1 = y • D R T z
      rw [map_smul,δ.liftKaehlerDifferential_comp_D,smul_eq_mul,mul_smul,span]
    rw [← back (Q.both.pull (Q.l i) (c • w)),read,mF,← read,mul_smul,back]
  change P.transportResidue
    ((Q.both.f (Q.l i) P.η.val.2 - Q.both.integral (Q.l i) (Q.r j) (r P.η.val.1.2)) *
      δ.liftKaehlerDifferential (l (Q.left.pull i P.ω.val.1.1)) -
     (Q.both.f (Q.l i) P.ω.val.2 - Q.both.integral (Q.l i) (Q.r j) (r P.ω.val.1.2)) *
      δ.liftKaehlerDifferential (r (Q.right.pull j P.η.val.1.2))) =
    P.transportResidue (δ.liftKaehlerDifferential (Q.both.pull (Q.l i)
      (P.η.val.2 • l P.ω.val.1.1)))
  rw [P.regular,map_zero,← sub_eq_zero.mp reg,← Q.lp,← Q.rp,mult,
    map_smul δ.liftKaehlerDifferential,smul_eq_mul]
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine Eq.trans (congrArg P.transportResidue ?_) (ex x)
  rw [hx]
  ring

end Q484.Crystal

