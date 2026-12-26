module

public import FourTermBound.DVMeshTable
public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

def Scale (L x : Vec n) (s : ℝ) := ∀ i, |x i| ≤ s*L i

def Generates (Y : Table n) := ∀ p : Pt n, ∃ q : Pt n, vecMul q Y = p

structure Family (A : Table n) (L : Vec n) (Y : Table n) (ω : Vec n) : Prop where
  nz : vol Y ≠ 0
  pos : ∀ i, 0 < ω i
  small : ∀ i, Scale L (asReal ((Y*A) i)) (ω i)

lemma centered (h : vol Y ≠ 0) (hn : ¬ Generates Y) :
    ∃ (q : Pt n) (z : Vec n), place Y z = asReal q ∧ Bounded z (1/2) ∧
      ∃ i, z i ≠ 0 ∧ ∀ j, z j ≠ 0 → ω j ≤ ω i := by
  unfold Generates at hn
  push Not at hn
  obtain ⟨p,hp⟩ := hn
  let y := index Y (asReal p)
  let u : Pt n := fun i => nearest (y i)
  let z := y - asReal u
  have he : place Y z = asReal (p-vecMul u Y) := by
    rw [show z = index Y (asReal p)-asReal u from rfl,map_sub,place_index h,place_int]
    ext i
    simp [asReal]
  have hx : z ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    apply hp u
    ext i
    have ht := congrFun he i
    simp only [Pi.zero_apply,asReal,Pi.sub_apply,Int.cast_sub] at ht
    exact Int.cast_injective (α:=ℝ) (by linarith only [ht])
  have hh : (univ.filter fun i => z i ≠ 0).Nonempty := by
    by_contra hc
    apply hx
    ext i
    by_contra ht
    exact hc ⟨i,by simpa using ht⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image _ ω hh
  refine ⟨_,z,he,?_,i,(mem_filter.mp hi).2,fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  intro j
  change |y j-(⌊y j+1/2⌋:ℝ)| ≤ 1/2
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (y j+1/2),Int.lt_floor_add_one (y j+1/2)]

lemma vol_replace (he : place Y z = asReal q) (i : Fin n) :
    vol (Y.updateRow i q) = z i * vol Y := by
  have ht : real (Y.updateRow i q) = (real Y).updateRow i (asReal q) := by
    ext j l
    rw [real_at,updateRow_apply,updateRow_apply]
    split <;> rfl
  rw [vol,ht,← he,show place Y z = ∑ j, z j • real Y j from vecMul_eq_sum z (real Y),
    det_updateRow_sum,smul_eq_mul]
  rfl

end DG.Mesh
end FourTerm
