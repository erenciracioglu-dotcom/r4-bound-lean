module

public import FourTermBound.DVPairedLoad
public import FourTermBound.DVFrame

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open DK Matrix
variable {u : Pt k} {ν : Vec a} {r : ℝ}

lemma Observed.small (ho : Observed R U F g b r u ν) : smallRow u (exp (b^5)) := by
  obtain ⟨_,ht,_⟩ := ho
  exact ht.small

lemma observed_zero (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (b : ℝ) (hr : 0 ≤ r) :
    Observed R U F g b r 0 0 := by
  refine ⟨fun _ => 1,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    simp [(exp_pos _).le]
  · simp
  · intro x p
    simp [rowValue]
  · intro x y s hs _ _ _
    rw [sub_self,norm_zero]
    positivity
  · rw [show testWave R U g 0 (fun _ => 1) 0 = (fun _ => 1) by
      funext x; simp [testWave,modeValue,rowValue],cavg.const U.box.present,norm_one]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hr)

def Records (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (b r : ℝ) (S : Frame k) :=
  S.good (b^5) ∧ ∀ i, i ∉ S.free → ∃ ν, Observed R U F g b r (S.M i) ν

theorem recorded (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (r : ℝ) (hb : 0 ≤ b) :
    ∃ S : Frame k, Records R U F g b r S ∧ ∀ (u : Pt k) (ν : Vec a),
      Observed R U F g b r u ν → ∀ i ∈ S.free, (S.M.updateRow i u).det = 0 := by
  let P (m : ℕ) := ∃ S : Frame k, Records R U F g b r S ∧ S.free.card = m
  have hP : ∃ m, P m := ⟨_,Frame.start k,⟨Frame.start_good (by positivity),
    fun i h => (h (mem_univ i)).elim⟩,rfl⟩
  obtain ⟨S,hs,he⟩ := Nat.find_spec hP
  refine ⟨S,hs,?_⟩
  intro u ν ho i hi
  by_contra hn
  let T : Frame k := ⟨S.M.updateRow i u,hn,S.free.erase i⟩
  have ht : Records R U F g b r T := by
    constructor
    · intro j
      by_cases hj : j = i
      · subst j
        simpa only [T,updateRow_self] using ho.small
      · simpa only [T,updateRow_ne hj] using hs.1 j
    · intro j hj
      by_cases hj' : j = i
      · subst j
        exact ⟨ν,by simpa only [T,updateRow_self] using ho⟩
      · have hf : j ∉ S.free := fun h => hj (mem_erase.mpr ⟨hj',h⟩)
        simpa only [T,updateRow_ne hj'] using hs.2 j hf
  have hm := Nat.find_min' hP (show P T.free.card from ⟨T,ht,rfl⟩)
  have hh : T.free.card+1 = S.free.card := card_erase_add_one hi
  omega

structure Pivots (a k : ℕ) where
  row : Fin k → Pt k
  ν : Fin k → Vec a
  D : ℤ
  A : Fin k → Vec a

def Pivots.relation (P : Pivots a k) (u c : Pt k) :=
  (∀ z : Vec k, ∑ j, (c j:ℝ)*rowValue (P.row j) z = P.D*rowValue u z) ∧
  ∀ i, ∑ j, (c j:ℝ)*P.ν j i = P.D*DJ.transpose P.A u i

structure Spans (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (b r : ℝ) (P : Pivots a k) : Prop where
  ne : P.D ≠ 0
  size : |(P.D:ℝ)| ≤ exp r
  rows : ∀ j, Observed R U F g b r (P.row j) (P.ν j)
  covers : ∀ u ν, Observed R U F g b r u ν →
    ∃ c, smallRow c (exp r) ∧ P.relation u c

end DJ
end FourTerm
