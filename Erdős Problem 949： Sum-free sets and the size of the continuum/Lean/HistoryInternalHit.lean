import HistoryReadGroup

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.External E949.Restriction E949.Restriction.Padding
open scoped FirstOrder Classical

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {κ E I R : M} {size group root top branch : M → M}
    {mark : M → M → M} {height closed : M → M}
    {coarse : M → M → M → M} {fine : M → M → M}
    {ι α : Type} [LinearOrder α] [OrderBot α]
    {idx : ι → M} {ord : α → M} {K : Data ι α} {rank : M → M → M}
    {P : M → Piece ι} {v : M → ι → ℚ}

def CandidateHit (E : M) (K : Data ι α) (P : M → Piece ι) (v : M → ι → ℚ) : Prop :=
  ∃ x y, x ∈ₘ E ∧ y ∈ₘ E ∧ ∃ T, Valid K T ∧ Extends T (P x) ∧ Extends T (P y) ∧
    v x + v y ∈ T.spectrum

variable (sys : System κ E I R size group root top branch mark height closed coarse fine)
    (read : ReadGroup K idx ord E branch height closed rank fine P v)
    {i z : M} {D : Finset ι}
include sys read

theorem System.move_danger (hi : i ∈ₘ I) {x : M} (hx : x ∈ₘ group i) (hz : z ∈ₘ group i)
    (sub : (↑D : Set ι) ⊆ decoded idx R)
    (danger : RootDanger K (P z) (v z) (decoded idx (root i)) D) :
    RootDanger K (P x) (v x) (decoded idx (root i)) D := by
  by_cases eq : x = z
  · exact eq.symm ▸ danger
  obtain ⟨_,_,m,_,co⟩ := read.aligned x z (sys.sub i hi x hx) (sys.sub i hi z hz)
    _ (sys.finiteRoot i hi) (sys.delta i hi x z hx hz eq) (sys.sameFine i hi x z hx hz)
  exact danger.transfer m (read.valid x (sys.sub i hi x hx))
    (fun a ha => sys.rootSub i hi (idx a) (sub ha)) (read_inter sys read hi hx hz eq) co

/-- A dangerous candidate anywhere in the group transfers to the first
endpoint of a pair selected by the internal strong matrix principle.
The collection of elements of group i can be countable externally. -/
theorem System.danger_hit (strong : Prep.Strong κ (fun a b c => rank a b = c))
    (hi : i ∈ₘ I) (hz : z ∈ₘ group i)
    (sub : (↑D : Set ι) ⊆ decoded idx R)
    (low : ord (E949.Ranked.rank K.ht K.pair D) ∈ₘ i)
    (danger : RootDanger K (P z) (v z) (decoded idx (root i)) D) :
    CandidateHit E K P v := by
  obtain ⟨x,y,hx,hy,ne,eq,cross⟩ := sys.group_high_pair strong hi
  have ex := sys.sub i hi x hx
  have ey := sys.sub i hi y hy
  obtain ⟨_,_,m,same,co⟩ := read.aligned x y ex ey _ (sys.finiteRoot i hi)
    (sys.delta i hi x y hx hy ne) eq
  have d := sys.move_danger read hi hx hz sub danger
  exact ⟨x,y,ex,ey,d.hit m (read.valid x ex) (read.valid y ey)
    (read_inter sys read hi hx hy ne) (read_clear sys read hi hx hy ne)
    (read_tall sys read hi hx hy cross) same (read.support x ex) (read.support y ey)
    co (read_leaf sys read hi hx low)⟩

theorem System.no_root_danger (strong : Prep.Strong κ (fun a b c => rank a b = c))
    (nohit : ¬ CandidateHit E K P v) (hi : i ∈ₘ I) (hz : z ∈ₘ group i)
    (sub : (↑D : Set ι) ⊆ decoded idx R)
    (low : ord (E949.Ranked.rank K.ht K.pair D) ∈ₘ i) :
    ¬ RootDanger K (P z) (v z) (decoded idx (root i)) D :=
  fun d => nohit (sys.danger_hit read strong hi hz sub low d)

#print axioms System.no_root_danger
end E949.Double
