import HistoryFiltered
import HistoryInternalHit
import HistorySeedExternalHit
import Level949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Double
open E949.External E949.Restriction E949.Restriction.Padding
variable {M ι : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ E I R : M} {size group root top branch : M → M}
  {mark : M → M → M} {height closed : M → M}
  {coarse : M → M → M → M} {fine : M → M → M}
  (sys : System κ E I R size group root top branch mark height closed coarse fine)
  {rank : M → M → M} {cover : M → M → M → Prop}

  {K : Data ι (Level M)} {idx : ι → M} {P : M → Piece ι} {w : M → ι → ℚ}

include sys in
theorem System.candidate_hit
    (read : ReadGroup K idx Level.val E branch height closed rank fine P w)
    (matrix : Prep.Strong κ (fun a b c => rank a b = c))
    {S : Finset ι}
    (ge : ∀ a b, a ≠ b → K.ht a ≤ K.pair a b)
    (close : ∀ a b z, a ≠ b → cover (idx a) (idx b) (idx z) → z ∈ K.closure a b)
    (scoords : ∀ a, a ∈ S ↔ idx a ∈ₘ R)
    (neg : ∀ x, x ∈ₘ E → w x ∉ (P x).spectrum)
    (dbl : ∀ x, x ∈ₘ E → w x + w x ∉ (P x).spectrum)
    (nonzero : ∀ x, x ∈ₘ E → ∀ a, (∃ q, opairM a q ∈ₘ x) → ∃ ξ, idx ξ = a ∧ w x ξ ≠ 0)
    (mirror : ∀ x y, x ∈ₘ E → y ∈ₘ E → ∀ J L, IsFiniteM J → IsFiniteM L →
      branch x ∩ₘ branch y = R → coarse R J x = coarse R L y →
      ∃ f send, Mirror K (P x) (P y) f send ∧ send (pull Subtype.val (w x)) = pull Subtype.val (w y))
    {i j u v : M}
    (hi : i ∈ₘ I) (hj : j ∈ₘ I) (ij : i ∈ₘ j)
    (hu : u ∈ₘ group i) (hv : v ∈ₘ group j)
    (above : (Ranked.rank K.ht K.pair S).val ∈ₘ i)
    (hits : hitsRoot root branch R (Ranked.rank K.ht K.pair S).val rank i v)
    (strong : ∀ b, b ∈ₘ (branch v \ₘ R) → top j ⊆ₘ rank (mark (root i) u) b)
    (covered : ∀ z, z ∈ₘ R → cover (mark (root i) u) (mark (root j) v) z) :
    CandidateHit E K P w := by
  by_contra nohit
  have eu := sys.sub i hi u hu
  have ev := sys.sub j hj v hv
  obtain ⟨ξ,ma,nx⟩ := nonzero u eu _ (sys.nonzero i hi u hu)
  obtain ⟨ζ,mb,ny⟩ := nonzero v ev _ (sys.nonzero j hj v hv)
  have diff : i ≠ j := by rintro rfl; exact mem_irreflM _ ij
  obtain ⟨_,_,m,corr⟩ := mirror u v eu ev _ _ (sys.finiteRoot i hi) (sys.finiteRoot j hj)
    (sys.cross i j hi hj diff u hu v hv) (sys.sameCoarse i j hi hj u hu v hv)
  have priv : ξ ∉ decoded idx (root i) := by
    change ¬ idx ξ ∈ₘ root i
    rw [ma]
    exact (mem_sdiffM.mp (sys.marked i hi u hu)).2
  have no := sys.no_root_danger read matrix nohit hi hu
    (D := S) (fun {a} ha => (scoords a).mp ha) above
  obtain ⟨seed,clear,high⟩ := cross_seed sys K idx hi hj ij hu hv (read.coord u eu)
    (read.coord v ev) scoords (fun a => (read.ht a).symm)
    (fun a b _ => by rw [read.pair]; exact fun _ h => h) ge close
    (fun a ha b hb => read.close R sys.finite a b ((scoords a).mp ha) ((scoords b).mp hb))
    ma mb nx ny above hits strong covered
  exact nohit ⟨u,v,eu,ev,m.cross_hit (read.valid u eu) (read.valid v ev) clear high
    (read.support u eu) (read.support v ev) corr seed (neg u eu) (dbl u eu) priv no⟩

#print axioms System.candidate_hit
end E949.Double
