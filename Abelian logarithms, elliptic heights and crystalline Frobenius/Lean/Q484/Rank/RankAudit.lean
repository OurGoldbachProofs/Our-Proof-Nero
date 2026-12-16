import Q484.Rank.ArbitraryComponent
import Q484.Rank.ArbitraryExtension
import Q484.Rank.ExtensionAnyLift
import Q484.Rank.AffineUnique
import Q484.Rank.UniversalTuple
import Q484.Rank.ArbitraryJoint
import Q484.Rank.BranchShift
import Q484.Rank.CounterRational
import Q484.Rank.TupleAllPlaces
import Q484.Rank.StructuralAllPlaces
import Q484.Rank.WaldschmidtAll

/-!
# Sections 9–11

The independence inputs are explicit hypotheses, separated according to
whether the application needs abelian, universal or mixed logarithms.

* The extension classification is Bost §5.2.3, (5.7)–(5.9) over an
  algebraically closed field of characteristic zero. Its source is dual
  to the Lie algebra of the dual abelian variety. Milne, Abelian Varieties
  (1986), pp. 119–120 gives an isogeny to the dual from an ample line
  bundle. In characteristic zero the derivative is an isomorphism.
  For a closed subgroup the restriction remains ample, giving the finite
  surjective étale composite in universal_tuple. The inverse up to a
  multiple is constructed in ComplementMultiple.
* CounterModel is the elliptic curve y²=x³−x with its functor of points
  and order-four automorphism over the algebraic closure. See Milne,
  Elliptic Curves I §4 pp. 38–39, II pp. 45–54 and III Remark 3.18(a).
  CounterNagellLutz is the integrality assertion in II Theorem 5.1 p. 64
  for a=−25 and b=0. CounterTwist transports the nontorsion point.
* The algorithmic assertion about input equations uses Ganz Theorem
  1.1(1) externally. structural_all_places identifies the maximum rank
  being computed and proves attainment and its equality with the local
  dimension and rational structural rank.
* For the simple case the kernel-intersection input is Ganz §3.1,
  pp. 12–13. Finite generation is Milne (1986), Remark 20.11, p. 149.
  Rational simplicity is expressed using Galois-stable connected closed
  geometric subgroups. The conclusion uses the same normalized logarithm
  for every subgroup and every rational quotient.
-/

namespace Q484.Rank

#print axioms arbitrary_component_relations
#print axioms arbitrary_extension
#print axioms extension_any_lift
#print axioms affine_unique
#print axioms universal_tuple
#print axioms arbitrary_joint
#print axioms joint_toric_rank_shift
#print axioms counter_rational
#print axioms tuple_all_places
#print axioms structural_all_places
#print axioms waldschmidt_all_subgroups

end Q484.Rank
