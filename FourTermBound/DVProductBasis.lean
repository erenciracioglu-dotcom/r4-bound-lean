module

public import FourTermBound.DVAffineMinor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}

abbrev Moving (j : ℕ) := Fin j ⊕ Pair j

def location : Moving j → Pos j
  | .inl i => .inl (some i)
  | .inr p => .inr p

def marks : Moving j → Bool → Var j
  | .inl _,false => none
  | .inl i,true => some i
  | .inr p,false => some p.val.1
  | .inr p,true => some p.val.2

def productCol (a c : Col j) := collect j (tensor a c)

def productLeft (c : Col j) : Col j →+ (Pos j → ℤ) where
  toFun a := productCol a c
  map_zero' := by
    have hh : tensor 0 c = 0 := by funext t; simp [tensor]
    rw [productCol,hh,map_zero]
  map_add' a b := by
    have hh : tensor (a+b) c = tensor a c + tensor b c := by
      funext t
      simp [tensor,add_mul]
    rw [productCol,hh,map_add]
    rfl

def productRight (a : Col j) : Col j →+ (Pos j → ℤ) where
  toFun c := productCol a c
  map_zero' := by
    have hh : tensor a 0 = 0 := by funext t; simp [tensor]
    rw [productCol,hh,map_zero]
  map_add' b c := by
    have hh : tensor a (b+c) = tensor a b + tensor a c := by
      funext t
      simp [tensor,mul_add]
    rw [productCol,hh,map_add]
    rfl

lemma product_basis (k : Moving j) :
    productCol (unitAt (marks k false)) (unitAt (marks k true)) = unitAt (location k) := by
  funext i
  change gather _ i = _
  rcases k with t|⟨⟨s,t⟩,hst⟩
  · rcases i with (_|i)|⟨⟨u,v⟩,huv⟩ <;> simp [gather,tensor,unitAt,marks,location]
  change s < t at hst
  rcases i with (_|i)|⟨⟨u,v⟩,huv⟩
  · simp [gather,tensor,unitAt,marks,location]
  · by_cases hi : i=s
    · simp [gather,tensor,unitAt,marks,location,hi,hst.ne]
    simp [gather,tensor,unitAt,marks,location,hi]
  change u < v at huv
  simp [gather,tensor,unitAt,marks,location,mul_ite,ite_and,Subtype.ext_iff]
  split_ifs <;> omega

lemma loc_inj : Function.Injective (location (j:=j)) := by
  rintro (i|p) (l|q) h <;> simp_all [location]

lemma moving_size (hj : j ≤ 3) : Fintype.card (Moving j × Bool) = 2*(j+j.choose 2) := by
  interval_cases j <;> decide

end Count
end Cubes
end FourTerm
