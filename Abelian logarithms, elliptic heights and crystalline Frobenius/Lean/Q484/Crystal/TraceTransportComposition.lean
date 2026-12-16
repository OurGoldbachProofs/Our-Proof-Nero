import Q484.Crystal.KahlerPrimitiveCompose
import Q484.Crystal.TraceTransportReduction

namespace Q484.Crystal
universe u
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 2200000
namespace PrimitiveCover
variable {B C T U V S X Y Z : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J H N K : Type*} (P : PrimitiveCover R B C T U V S L M J)
  (Q : PrimitiveCover R U V S X Y Z H N K)

theorem trace_composite_rows (i : L) (j : M) (k : H) (m : N)
    (a : L × H) (b : M × N)
    (x : Fin 2 → (curveCech R B C T).homology)
    (y : Fin 2 → (curveCech R U V S).homology)
    (z : Fin 2 → (curveCech R X Y Z).homology) (hz : LinearIndependent R z)
    (A D E : Matrix (Fin 2) (Fin 2) R)
    (ha : ∀ l, P.homologyMap i j (x l) = ∑ r, A l r • y r)
    (hd : ∀ l, Q.homologyMap k m (y l) = ∑ r, D l r • z r)
    (he : ∀ l, (P.compose Q).homologyMap a b (x l) = ∑ r, E l r • z r) :
    E = A * D := by
  apply trace_transport_rows z hz
  intro l
  rw [← he,(P.compose Q).homology_independent (i,k) (j,m) a b,
    P.compose_homology Q i j k m,LinearMap.comp_apply,ha,map_sum]
  simp only [map_smul,hd,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

end PrimitiveCover
end Q484.Crystal
