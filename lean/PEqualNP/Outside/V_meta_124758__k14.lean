import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124758__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Nat renaming beq → F, lor → I, land → U, eq_of_testBit_eq → X, testBit_land → jy, beq_eq → jv, testBit_lor → jz, succ → jc, testBit_xor → jf, testBit_two_pow_sub_one → ji, or_comm → jn, and_comm → jr, sub → js, and_self → jB, ble → jD, and_assoc → jF, xor → jH, mul_comm → jL, pow_succ → jM, lt_of_succ_lt_succ → jN, div_lt_of_lt_mul → jS, le_of_not_lt → xx, ble_eq → xc, testBit_div_two_pow → xe, testBit_mod_two_pow → xf, xor_assoc → xo, or_zero → xp, succ_lt_succ → xw, zero_lt_succ → xA, or_assoc → xC, xor_self → xE, zero_or → xF, add → xG, rec → xI
open Or renaming inr → G, inl → V
open Finset renaming mem_insert → H, mem_singleton → N, card_insert_of_notMem → O, mem_filter → Y, mem_union_right → jj, mem_union_left → jx, insert_subset_insert → jg, card_singleton → jk, mem_insert_self → jl, mem_erase → jo, mem_insert_of_mem → jp, card_union_le → jC, card_insert_le → jG, mem_singleton_self → jO, subset_union_right → jP, insert_eq_of_mem → jY, erase_subset → jZ, mem_union → xj, singleton_subset_iff → xy, mem_image_of_mem → xd, filter_insert → xl, pair_comm → xu
open Bool renaming false_eq_true → J, rec → Z, not_true → jt, or_eq_true → jE, and_eq_true_iff → jI, eq_false_iff → xz, not_eq_true' → xh, not_false → xi, and_eq_true → xk, and_self → xn, and_false → xD
open List renaming mem_toFinset → jq, length_cons → ja, toFinset_card_of_nodup → jb, nodup_cons → jd, mem_cons → je, getD_eq_getElem?_getD → jh, length_map → jm, getElem_mem → ju, map_cons → jw, mem_map → jA, getElem?_eq_getElem → jJ, mem_cons_of_mem → jK, any_eq_true → jQ, rec → jR, toFinset_cons → jT, mem_append → jU, sum_cons → jW, eq_nil_of_length_eq_zero → jX, any_append → xv, append_assoc → xq, mem_filter → xg, all_eq_true → xm, getD_cons_succ → xr, getD_cons_zero → xt, nil_append → xB, range → xH
open Prod renaming snd → jV
abbrev F0 := Finset
abbrev L0 := List
abbrev B0 := Bool
section LiveT
variable {α:Type} [DecidableEq α] (bop:α->α->F0 α) (uop:α->F0 α) (goal:α)
def yi:ℕ->ℕ->F0 α->Prop
 | 0,_,av=>goal∈av
 | k+1,t,av=>yi k t av∨
     (∃ a∈av,∃ b∈av,a≠b∧∃ z∈bop a b,yi k t (insert z av))∨
     (1<=t∧∃ a∈av,∃ z∈uop a,yi k (t - 1) (insert z av))
def yb:ℕ->ℕ->F0 α->F0 α->Prop
 | 0,_,av0,av=>av⊆av0
 | u+1,t,av0,av=>yb u t av0 av∨
     (∃ a∈av0,∃ b∈av0,a≠b∧∃ z∈bop a b,yb u t (insert z av0) av)∨
     (1<=t∧∃ a∈av0,∃ z∈uop a,yb u (t - 1) (insert z av0) av)
def qW (vh:B0) (A:F0 α) (z:α):Prop:=
 match vh with
 | false=>∃ a b,a≠b∧A={a,b}∧z∈bop a b
 | true=>∃ a,A={a}∧z∈uop a
def yB (s:F0 α) (vh:B0) (z:α) (s':F0 α):Prop:=
 ∃ A xR:F0 α,qW bop uop vh A z∧z∉s∧s=A ∪ xR∧s'=insert z xR
def xT:L0 (B0 × α)->ℕ->F0 α->Prop
 | [],_,s=>s={goal}
 | (false,z)::zs,t,s=>∃ s',yB bop uop s false z s'∧xT zs t s'
 | (true,z)::zs,t,s=>1<=t∧∃ s',yB bop uop s true z s'∧xT zs (t - 1) s'
variable {bop uop goal}
theorem buildT_mono_k {k n t:ℕ} {av:F0 α} (h:yi bop uop goal k t av) (hle:k<=n):
   yi bop uop goal n t av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact V ih
theorem buildT_mono_t {k t1 t2:ℕ} {av:F0 α} (h:yi bop uop goal k t1 av) (hle:t1<=t2):
   yi bop uop goal k t2 av:=by
 induction k generalizing t1 t2 av with
 | zero=>exact h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hle)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
   · exact G (G ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem qu {k t:ℕ} {av:F0 α} (h:yi bop uop goal k t av):
   yi bop uop goal k (min t k) av:=by
 induction k generalizing t av with
 | zero=>exact h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (buildT_mono_t (ih skip) (by omega))
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,buildT_mono_t (ih tail) (by omega)⟩)
   · have hsub:min (t - 1) k=min t (k+1) - 1:=by omega
     exact G (G ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem vF {k t:ℕ} {av1 av2:F0 α} (h:yi bop uop goal k t av1) (hsub:av1⊆av2):
   yi bop uop goal k t av2:=by
 induction k generalizing t av1 av2 with
 | zero=>exact hsub h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hsub)
   · exact G (V ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (jg z hsub)⟩)
   · exact G (G ⟨ht,a,hsub ha,z,hz,ih tail (jg z hsub)⟩)
theorem aq {u t1 t2:ℕ} {av0 av:F0 α}
   (h:yb bop uop u t1 av0 av) (hle:t1<=t2):yb bop uop u t2 av0 av:=by
 induction u generalizing t1 t2 av0 with
 | zero=>exact h
 | succ u ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hle)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
   · exact G (G ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem yW {u t:ℕ} {av0 av1 av2:F0 α}
   (h:yb bop uop u t av0 av1) (hsub:av2⊆av1):yb bop uop u t av0 av2:=by
 induction u generalizing t av0 with
 | zero=>exact hsub.trans h
 | succ u ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
   · exact G (G ⟨ht,a,ha,z,hz,ih tail⟩)
theorem vV {u m tu tm:ℕ} {av0 av:F0 α}
   (hr:yb bop uop u tu av0 av) (hb:yi bop uop goal m tm av):
   yi bop uop goal (u+m) (tu+tm) av0:=by
 induction u generalizing tu av0 with
 | zero=>simpa using buildT_mono_t (vF hb hr) (Nat.le_add_left tm tu)
 | succ u ih=>
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
   · have hsub:tu - 1+tm=tu+tm - 1:=by omega
     exact G (G ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem vs {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av):
   yb bop uop (u+1) t av0 av:=V h
theorem vB {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av)
   {a b z:α} (ha:a∈av) (hb:b∈av) (hab:a≠b) (hz:z∈bop a b):
   yb bop uop (u+1) t av0 (insert z av):=by
 induction u generalizing t av0 with
 | zero=>exact G (V ⟨a,h ha,b,h hb,hab,z,hz,jg z h⟩)
 | succ u ih=>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨ht,x,hx,w,hw,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · exact G (G ⟨ht,x,hx,w,hw,ih tail⟩)
theorem vC {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av)
   {a z:α} (ha:a∈av) (hz:z∈uop a):
   yb bop uop (u+1) (t+1) av0 (insert z av):=by
 induction u generalizing t av0 with
 | zero=>exact G (G ⟨Nat.succ_pos t,a,h ha,z,hz,jg z h⟩)
 | succ u ih=>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨ht,x,hx,w,hw,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · have hsub:t - 1+1=t:=by omega
     exact G (G ⟨by omega,x,hx,w,hw,by simpa [hsub] using ih tail⟩)
theorem zt {u t:ℕ} {av0 s s':F0 α} {vh:B0} {z:α}
   (hr:yb bop uop u t av0 s) (hs:yB bop uop s vh z s'):
   yb bop uop (u+1) (t+vh.toNat) av0 s':=by
 rcases hs with ⟨A,xR,hok,_,hseq,rfl⟩
 have hsub:xR⊆s:=hseq ▸ jP
 cases vh with
 | false=>
   rcases hok with ⟨a,b,hab,rfl,hz⟩
   have ha:a∈s:=hseq ▸ jx _ (by simp)
   have hb:b∈s:=hseq ▸ jx _ (by simp)
   simpa using yW (vB hr ha hb hab hz) (jg z hsub)
 | true=>
   rcases hok with ⟨a,rfl,hz⟩
   have ha:a∈s:=hseq ▸ jx _ (by simp)
   simpa using yW (vC hr ha hz) (jg z hsub)
theorem vw {zs:L0 (B0 × α)} {t1 t2:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t1 s) (hle:t1<=t2):xT bop uop goal zs t2 s:=by
 induction zs generalizing t1 t2 s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,ih htl hle⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     exact ⟨by omega,s',hs,ih htl (by omega)⟩
theorem vT {k t:ℕ} {av:F0 α} (h:yi bop uop goal k t av):
   ∃ zs:L0 (B0 × α),zs.length<=k∧∃ s⊆av,xT bop uop goal zs t s:=by
 induction k generalizing t av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},xy.mpr h,rfl⟩
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
     exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
   · obtain ⟨zs,hlen,s1,hs1,htr⟩:=ih tail
     by_cases sub:s1⊆av
     · exact ⟨zs,Nat.le_succ_of_le hlen,s1,sub,htr⟩
     · have hzmem:z∈s1:=by
         by_contra hn; apply sub; intro u hu
         rcases H.mp (hs1 hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z∉av:=fun hh=>sub ((jY hh) ▸ hs1)
       let xR:=s1.erase z
       have hrest:xR⊆av:=by
         intro u hu; have hu':=jo.mp hu
         exact (H.mp (hs1 hu'.2)).resolve_left hu'.1
       let s:F0 α:=({a,b}:F0 α) ∪ xR
       have hs:s⊆av:=Finset.union_subset (Finset.insert_subset ha (xy.mpr hb)) hrest
       refine ⟨(false,z)::zs,Nat.succ_le_succ hlen,s,hs,insert z xR,
         ⟨{a,b},xR,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [xR,Finset.insert_erase hzmem] using htr
   · obtain ⟨zs,hlen,s1,hs1,htr⟩:=ih tail
     by_cases sub:s1⊆av
     · exact ⟨zs,Nat.le_succ_of_le hlen,s1,sub,vw htr (by omega)⟩
     · have hzmem:z∈s1:=by
         by_contra hn; apply sub; intro u hu
         rcases H.mp (hs1 hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z∉av:=fun hh=>sub ((jY hh) ▸ hs1)
       let xR:=s1.erase z
       have hrest:xR⊆av:=by
         intro u hu; have hu':=jo.mp hu
         exact (H.mp (hs1 hu'.2)).resolve_left hu'.1
       let s:F0 α:={a} ∪ xR
       have hs:s⊆av:=Finset.union_subset (xy.mpr ha) hrest
       refine ⟨(true,z)::zs,Nat.succ_le_succ hlen,s,hs,ht,insert z xR,
         ⟨{a},xR,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [xR,Finset.insert_erase hzmem] using htr
theorem zy {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s):yi bop uop goal zs.length t s:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; rw [h]; exact jO goal
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
     have hb:=ih htl
     have hsub:insert z xR⊆insert z s:=jg z (hseq ▸ jP)
     exact G (V ⟨a,hseq ▸ jx _ (by simp),
       b,hseq ▸ jx _ (by simp),hab,z,hz,vF hb hsub⟩)
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
     have hb:=ih htl
     have hsub:insert z xR⊆insert z s:=jg z (hseq ▸ jP)
     exact G (G ⟨ht,a,hseq ▸ jx _ (by simp),z,hz,vF hb hsub⟩)
theorem yc {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s):s.card<=zs.length+1:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; simp [h]
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=ih htl; rw [O hzr] at ht
     have hu:=jC ({a,b}:F0 α) xR
     have h1:=jG a {b}; simp only [jk] at h1
     simp only [ja]; omega
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=ih htl; rw [O hzr] at ht
     have hu:=jC ({a}:F0 α) xR
     simp only [jk,ja] at hu ⊢; omega
theorem zx (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   (huop:∀ a,∀ z∈uop a,D z->D a)
   {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α} (h:xT bop uop goal zs t s):
   ∃ w∈s,D w:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · exact ⟨a,jx _ (by simp),huop a w hz hD⟩
     · exact ⟨w,jj _ hw,hD⟩
theorem zR (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   {zs:L0 (B0 × α)} {s:F0 α} (h:xT bop uop goal zs 0 s):
   ∃ w∈s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨ht,_⟩; omega
theorem vf (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s) (hc:s.card=zs.length+1):
   ∃ w∈s,D w:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=yc htl; rw [O hzr] at ht
     have hu:=jC ({a,b}:F0 α) xR
     have h1:=jG a {b}; simp only [jk] at h1
     have hcard':(insert z xR).card=zs.length+1:=by
       rw [O hzr]; simp only [ja] at hc; omega
     obtain ⟨w,hw,hD⟩:=ih htl hcard'
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=yc htl; rw [O hzr] at ht
     have hu:=jC ({a}:F0 α) xR
     simp only [jk,ja] at hu hc; omega
end LiveT
section PorT
variable (bop:ℕ->ℕ->F0 ℕ) (uop:ℕ->F0 ℕ) (goal:ℕ)
def vl (ls:ℕ) (s:F0 ℕ) (vh:B0) (z:ℕ) (s':F0 ℕ):Prop:=
 ∃ A xR:F0 ℕ,qW bop uop vh A z∧(ls=0∨ls∈A∨ls < z)∧
   z∉s∧s=A ∪ xR∧s'=insert z xR
def yI:ℕ->L0 (B0 × ℕ)->ℕ->F0 ℕ->Prop
 | _,[],_,s=>s={goal}
 | ls,(false,z)::zs,t,s=>∃ s',vl bop uop ls s false z s'∧yI z zs t s'
 | ls,(true,z)::zs,t,s=>1<=t∧∃ s',vl bop uop ls s true z s'∧yI z zs (t - 1) s'
variable {bop uop goal}
theorem yp {ls:ℕ} {zs:L0 (B0 × ℕ)} {t:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t s):xT bop uop goal zs t s:=by
 induction zs generalizing ls t s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,hok,_,hz,hs,hs'⟩,htl⟩
     exact ⟨s',⟨A,xR,hok,hz,hs,hs'⟩,ih htl⟩
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,hok,_,hz,hs,hs'⟩,htl⟩
     exact ⟨ht,s',⟨A,xR,hok,hz,hs,hs'⟩,ih htl⟩
theorem qc {ls:ℕ} {zs:L0 (B0 × ℕ)} {t1 t2:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t1 s) (hle:t1<=t2):yI bop uop goal ls zs t2 s:=by
 induction zs generalizing ls t1 t2 s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,ih htl hle⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     exact ⟨by omega,s',hs,ih htl (by omega)⟩
theorem vU {ls:ℕ} {zs:L0 (B0 × ℕ)} {t:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t s):yI bop uop goal ls zs (min t zs.length) s:=by
 induction zs generalizing ls t s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,qc (ih htl) (by simp only [ja]; omega)⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     have hsub:min (t - 1) zs.length=min t (zs.length+1) - 1:=by omega
     exact ⟨by simp only [ja]; omega,s',hs,by simpa [ja,hsub] using ih htl⟩
lemma qx {s0 s1 s2:F0 ℕ} {u1 u2:B0} {z1 z2:ℕ}
   (h1:yB bop uop s0 u1 z1 s1) (h2:yB bop uop s1 u2 z2 s2)
   (hnot:¬ vl bop uop z1 s1 u2 z2 s2):
   (∃ s'⊆s0,yB bop uop s' u1 z1 s2)∨
   (z2 < z1∧∃ sm,yB bop uop s0 u2 z2 sm∧yB bop uop sm u1 z1 s2):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ jl _ _)
 have hcond:¬ (z1=0∨z1∈A2∨z1 < z2):=fun hc=>
   hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1∉A2:=fun hm=>hcond (G (V hm))
 have hlt:z2 < z1:=by
   have hle:z2<=z1:=xx (fun h=>hcond (G (G h)))
   omega
 have hz1_r2:z1∈r2:=by
   have hm:z1∈A2 ∪ r2:=hs1' ▸ hs1 ▸ jl _ _
   exact (xj.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1∉Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1∉r1:=fun hm=>hz1_0 (hs0 ▸ jj _ hm)
 have hr1_eq:r1=A2 ∪ Q:=by
   ext x
   have hmem:x∈insert z1 r1↔x∈insert z1 (A2 ∪ Q):=by
     have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
     rw [this,Finset.union_insert]
   by_cases hx:x=z1
   · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
   · simpa [H,hx] using hmem
 by_cases hz2_0:z2∈s0
 · left
   have hz2_nr1:z2∉r1:=fun hm=>hz2_1 (hs1 ▸ jp hm)
   have hz2_A1:z2∈A1:=(xj.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   · rw [hs0,hr1_eq]; exact Finset.union_subset_union_right jP
   · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ jP)) hm)
   · ext x; simp only [xj,H]
     constructor
     · rintro (h | h)
       · exact V h
       · exact G (G h)
     · rintro (h | rfl | h)
       · exact V h
       · exact V hz2_A1
       · exact G h
   · rw [hs2,hr2_eq,Finset.insert_comm]
 · right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
     ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
     ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   · rw [hs0,hr1_eq]; ext x; simp only [xj]; tauto
   · intro hm; rcases H.mp hm with he | hm'
     · exact hne he
     · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ jP)) hm')
   · rw [Finset.union_insert]
   · rw [hs2,hr2_eq,Finset.insert_comm]
def vN:L0 ℕ->L0 ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b∨(a=b∧vN xs ys)
 | _,_=>False
lemma zk (pfx:L0 ℕ) {xs ys:L0 ℕ} (h:vN xs ys):
   vN (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact G ⟨rfl,ih⟩
lemma ql:∀ (t:ℕ) (P:L0 ℕ->Prop),
   (∃ xs,xs.length=t∧P xs)->
   ∃ xs,xs.length=t∧P xs∧∀ ys,ys.length=t->P ys->¬ vN ys xs:=by
 intro t; induction t with
 | zero=>
   intro P ⟨xs,hlen,hP⟩
   have hx:xs=[]:=jX hlen
   subst hx
   exact ⟨[],rfl,hP,fun ys hly _=>by rw [jX hly]; exact id⟩
 | succ t ih=>
   intro P hex
   classical
   have hex_hd:∃ a:ℕ,∃ tl:L0 ℕ,tl.length=t∧P (a::tl):=by
     rcases hex with ⟨xs,hlen,hP⟩
     cases xs with
     | nil=>simp at hlen
     | cons a tl=>exact ⟨a,tl,jc.inj hlen,hP⟩
   let a0:=Nat.find hex_hd
   have ha0:∃ tl:L0 ℕ,tl.length=t∧P (a0::tl):=Nat.find_spec hex_hd
   obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
   refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
   cases ys with
   | nil=>simp at hly
   | cons b yt=>
     rcases hlex with hlt | ⟨rfl,hlex'⟩
     · exact Nat.find_min hex_hd hlt ⟨yt,jc.inj hly,hPy⟩
     · exact htl_min yt (jc.inj hly) hPy hlex'
def yx:L0 (B0 × ℕ)->ℕ
 | []=>0
 | (u,_)::zs=>u.toNat+yx zs
lemma vW (p q:L0 (B0 × ℕ)):yx (p++q)=yx p+yx q:=by
 induction p with
 | nil=>simp [yx]
 | cons a p ih=>rcases a with ⟨u,z⟩; simp [yx,ih,Nat.add_assoc]
def yo (bop:ℕ->ℕ->F0 ℕ) (uop:ℕ->F0 ℕ):
   L0 (B0 × ℕ)->F0 ℕ->F0 ℕ->Prop
 | [],s0,s=>s=s0
 | (u,z)::zs,s0,s=>∃ sm,yB bop uop s0 u z sm∧yo bop uop zs sm s
lemma zD {p q:L0 (B0 × ℕ)} {s0 s1 s2:F0 ℕ}
   (h1:yo bop uop p s0 s1) (h2:yo bop uop q s1 s2):
   yo bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1; exact h2
 | cons a p ih=>
   rcases a with ⟨u,z⟩
   rcases h1 with ⟨sm,hs,htr⟩
   exact ⟨sm,hs,ih htr⟩
lemma vt {p q:L0 (B0 × ℕ)} {t:ℕ} {s0 s1:F0 ℕ}
   (h1:yo bop uop p s0 s1) (h2:xT bop uop goal q t s1):
   xT bop uop goal (p++q) (yx p+t) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1; simpa [yx] using h2
 | cons a p ih=>
   rcases a with ⟨u,z⟩
   rcases h1 with ⟨sm,hs,htr⟩
   cases u with
   | false=>
     simpa [yx] using ⟨sm,hs,ih htr⟩
   | true=>
     have hsub:1+yx p+t - 1=yx p+t:=by omega
     exact ⟨by simp [yx]; omega,sm,hs,by simpa [yx,Nat.add_assoc,hsub] using ih htr⟩
lemma zd {p:L0 (B0 × ℕ)} {av0 s0 s:F0 ℕ}
   (hsub:s0⊆av0) (h:yo bop uop p s0 s):
   yb bop uop p.length (yx p) av0 s:=by
 have go:∀ (p:L0 (B0 × ℕ)) (u tu:ℕ) (s1 s2:F0 ℕ),
     yb bop uop u tu av0 s1->yo bop uop p s1 s2->
     yb bop uop (u+p.length) (tu+yx p) av0 s2:=by
   intro p; induction p with
   | nil=>intro u tu s1 s2 hr heq; subst heq; simpa [yx] using hr
   | cons a p ih=>
     rcases a with ⟨isU,z⟩
     intro u tu s1 s2 hr ⟨sm,hst,htr⟩
     have hr':=zt hr hst
     have res:=ih (u+1) (tu+isU.toNat) sm s2 hr' htr
     simpa [ja,yx,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 s0 s hsub h
lemma zB {len_min t_tot:ℕ} {av0 s0:F0 ℕ} {full_zs:L0 (B0 × ℕ)}
   (hs0:s0⊆av0)
   (hmin_len:∀ zs,zs.length < len_min->∀ s⊆av0,¬ xT bop uop goal zs t_tot s)
   (hmin_lex:∀ ys,ys.length=len_min->
     (∃ s'⊆av0,xT bop uop goal ys t_tot s')->¬ vN (ys.map jV) (full_zs.map jV)):
   ∀ (sfx pfx:L0 (B0 × ℕ)) (t_rem:ℕ) (s:F0 ℕ),
     pfx++sfx=full_zs->
     full_zs.length=len_min->
     yx pfx+t_rem<=t_tot->
     yo bop uop pfx s0 s->
     xT bop uop goal sfx t_rem s->
     yI bop uop goal ((pfx.map jV).getLastD 0) sfx t_rem s:=by
 intro sfx; induction sfx with
 | nil=>intro pfx t_rem s _ _ _ _ htr; exact htr
 | cons p2 sfx ih=>
   rcases p2 with ⟨u2,z2⟩
   intro pfx t_rem s heq_full hlen htb hreach htr
   have hstep_data:(u2=true->1<=t_rem)∧
       ∃ s_next,yB bop uop s u2 z2 s_next∧xT bop uop goal sfx (t_rem - u2.toNat) s_next:=by
     cases u2 with
     | false=>
       rcases htr with ⟨s_next,hst2,htl⟩
       exact ⟨(fun h=>by cases h),s_next,hst2,by simpa using htl⟩
     | true=>
       rcases htr with ⟨ht1,s_next,hst2,htl⟩
       exact ⟨fun _=>ht1,s_next,hst2,by simpa using htl⟩
   obtain ⟨hu2_t,s_next,hst2,htr_tl⟩:=hstep_data
   have hpor2:vl bop uop ((pfx.map jV).getLastD 0) s u2 z2 s_next:=by
     cases hpeq:pfx.reverse with
     | nil=>
       have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
       subst hp
       rcases hst2 with ⟨A,xR,hok,hz,hs,hs'⟩
       exact ⟨A,xR,hok,V rfl,hz,hs,hs'⟩
     | cons p1 prev_rev=>
       rcases p1 with ⟨u1,z1⟩
       have hp:pfx=prev_rev.reverse++[(u1,z1)]:=by
         have:=congrArg List.reverse hpeq; simpa using this
       have hlast:(pfx.map jV).getLastD 0=z1:=by rw [hp]; simp
       rw [hlast]
       by_contra hnot
       have hsplit:∃ s_prev,yo bop uop prev_rev.reverse s0 s_prev∧yB bop uop s_prev u1 z1 s:=by
         rw [hp] at hreach
         have go:∀ L s_cur,yo bop uop (L++[(u1,z1)]) s_cur s->
             ∃ s_prev,yo bop uop L s_cur s_prev∧yB bop uop s_prev u1 z1 s:=by
           intro L; induction L with
           | nil=>
             intro s_cur hr
             simp only [xB] at hr
             rcases hr with ⟨sm,hs1,hsm⟩
             change s=sm at hsm; subst hsm
             exact ⟨s_cur,rfl,hs1⟩
           | cons a us ihp=>
             rcases a with ⟨ua,za⟩
             intro s_cur hr
             rcases hr with ⟨sm,hsu,htr_u⟩
             obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
             exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
         exact go prev_rev.reverse s0 hreach
       obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
       have huc_pfx:yx pfx=yx prev_rev.reverse+u1.toNat:=by
         rw [hp,vW]; simp [yx]
       rcases qx hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
       · have hr_av:yb bop uop prev_rev.reverse.length (yx prev_rev.reverse) av0 s':=
           yW (zd hs0 hr_prev) hs'sub
         have htr_short:xT bop uop goal ((u1,z1)::sfx) (u1.toNat+(t_rem - u2.toNat)) s':=by
           cases u1 with
           | false=>exact ⟨s_next,hst_short,by simpa using htr_tl⟩
           | true=>exact ⟨by simp,s_next,hst_short,by simpa using htr_tl⟩
         have hb_tl:=zy htr_short
         have hb_all:=vV hr_av hb_tl
         have htb':yx prev_rev.reverse+(u1.toNat+(t_rem - u2.toNat))<=t_tot:=by
           cases u2 with
           | false=>simp at*; omega
           | true=>have:=hu2_t rfl; simp at*; omega
         obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=vT (buildT_mono_t hb_all htb')
         have hlt_t:zs'.length < len_min:=by
           rw [← heq_full,hp] at hlen; simp only [List.length_append,ja,List.length_nil] at hlen hzs'_le ⊢; omega
         exact hmin_len zs' hlt_t s_w hs_w htr_w
       · let ys:=prev_rev.reverse++((u2,z2)::(u1,z1)::sfx)
         have htail_sw:xT bop uop goal ((u2,z2)::(u1,z1)::sfx) (u1.toNat+t_rem) s_prev:=by
           cases u2 with
           | false=>
             cases u1 with
             | false=>exact ⟨sm,hst_a,s_next,hst_b,by simpa using htr_tl⟩
             | true=>exact ⟨sm,hst_a,by simp,s_next,hst_b,by simpa using htr_tl⟩
           | true=>
             have h1:=hu2_t rfl
             cases u1 with
             | false=>exact ⟨by simp; omega,sm,hst_a,s_next,hst_b,by simpa using htr_tl⟩
             | true=>
               have hsub:true.toNat+t_rem - 1 - 1=t_rem - 1:=by simp
               exact ⟨by simp,sm,hst_a,by simp; omega,s_next,hst_b,by simpa [hsub] using htr_tl⟩
         have htr_ys:xT bop uop goal ys t_tot s0:=
           vw (vt hr_prev htail_sw) (by omega)
         have hlen_ys:ys.length=len_min:=by
           rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,ja,List.length_nil] at hlen ⊢; omega
         have hlex:vN (ys.map jV) (full_zs.map jV):=by
           have heq:full_zs=prev_rev.reverse++((u1,z1)::(u2,z2)::sfx):=by rw [← heq_full,hp]; simp
           rw [heq]; simp only [ys,List.map_append,jw]
           exact zk (prev_rev.reverse.map jV) (V hlt)
         exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':yo bop uop (pfx++[(u2,z2)]) s0 s_next:=
     zD hreach ⟨s_next,hst2,rfl⟩
   have heq':(pfx++[(u2,z2)])++sfx=full_zs:=by simpa [xq] using heq_full
   have hlast':((pfx++[(u2,z2)]).map jV).getLastD 0=z2:=by simp
   have htb':yx (pfx++[(u2,z2)])+(t_rem - u2.toNat)<=t_tot:=by
     rw [vW]; simp only [yx,Nat.add_zero]
     cases u2 with
     | false=>simp at*; omega
     | true=>have:=hu2_t rfl; simp at*; omega
   have htl_por:=ih (pfx++[(u2,z2)]) (t_rem - u2.toNat) s_next heq' hlen htb' hreach' htr_tl
   rw [hlast'] at htl_por
   cases u2 with
   | false=>exact ⟨s_next,hpor2,by simpa using htl_por⟩
   | true=>exact ⟨hu2_t rfl,s_next,hpor2,by simpa using htl_por⟩
theorem qq {k t:ℕ} {av0:F0 ℕ} (h:yi bop uop goal k t av0):
   ∃ zs:L0 (B0 × ℕ),zs.length<=k∧∃ s⊆av0,yI bop uop goal 0 zs t s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=vT h
 have hex:∃ n:ℕ,∃ zs:L0 (B0 × ℕ),zs.length=n∧∃ s⊆av0,xT bop uop goal zs t s:=
   ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let n:=Nat.find hex
 have hn_le:n<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have hn_spec:∃ xs:L0 ℕ,xs.length=n∧
     ∃ zs:L0 (B0 × ℕ),zs.map jV=xs∧∃ s⊆av0,xT bop uop goal zs t s:=by
   obtain ⟨zs,hlen,s,hs,htr⟩:=Nat.find_spec hex
   exact ⟨zs.map jV,by simp [hlen,n],zs,rfl,s,hs,htr⟩
 have hmin_len:∀ zs,zs.length < n->∀ s⊆av0,¬ xT bop uop goal zs t s:=
   fun zs hlt s hs htr=>Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨xs,_,⟨zs,hmap,s,hs,htr⟩,hlex_min⟩:=
   ql n (fun xs=>∃ zs:L0 (B0 × ℕ),zs.map jV=xs∧∃ s⊆av0,xT bop uop goal zs t s) hn_spec
 have hzs_len:zs.length=n:=by
   have:=congrArg List.length hmap; simp only [jm] at this; omega
 have hmin_lex:∀ ys,ys.length=n->(∃ s'⊆av0,xT bop uop goal ys t s')->
     ¬ vN (ys.map jV) (zs.map jV):=by
   intro ys hyl hpy
   rw [hmap]
   exact hlex_min (ys.map jV) (by simp [hyl]) ⟨ys,rfl,hpy⟩
 refine ⟨zs,hzs_len ▸ hn_le,s,hs,?_⟩
 have zh:=zB hs hmin_len hmin_lex zs [] t s rfl hzs_len (by simp [yx]) rfl htr
 simpa using zh
end PorT
section PackedAndPerm
def aM (hi lo:ℕ):ℕ:=I (Nat.shiftLeft hi 60) lo
def ai (P:ℕ):ℕ:=js (Nat.shiftLeft 1 P) 1
lemma ak (P:ℕ):ai P=2^P - 1:=by
 unfold ai; change (1 <<< P) - 1=2^P - 1; rw [Nat.shiftLeft_eq,Nat.one_mul]
def xW:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*xW L
def yK (K:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (_,lb)::xR=>(32+K - lb)+64*yK K xR
def xO (x l:ℕ):ℕ:=(x >>> (6*l))&&&63
lemma ve (x l:ℕ):xO x l=(x / 64^l) % 64:=by
 unfold xO
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
   have:(64:ℕ)=2^6:=by decide
   rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma yv (x:ℕ):xO x 0=x % 64:=by rw [ve]; simp
lemma yy (x l:ℕ):xO x (l+1)=xO (x / 64) l:=by
 rw [ve,ve,Nat.div_div_eq_div_mul,jM,jL]
lemma aB (x l:ℕ):xO x l < 64:=by
 rw [ve]; exact Nat.mod_lt _ (by decide)
lemma qJ {x L l:ℕ} (hx:x < 64^L) (hl:L<=l):xO x l=0:=by
 rw [ve]
 have hle:64^L<=64^l:=Nat.pow_le_pow_right (by decide) hl
 rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma yH (x y l:ℕ):xO (x&&&y) l=xO x l&&&xO y l:=by
 unfold xO
 apply X; intro r
 simp only [jy,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma vi (x y l:ℕ):xO (x|||y) l=xO x l|||xO y l:=by
 unfold xO
 apply X; intro r
 simp only [jy,jz,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma vr:∀ (L x y:ℕ),x < 64^L->y < 64^L->
   (∀ l < L,xO x l+xO y l < 64)->
   x+y < 64^L∧∀ l < L,xO (x+y) l=xO x l+xO y l:=by
 intro L; induction L with
 | zero=>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
   intro x y hx hy hsum
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hy':y / 64 < 64^L:=jS (by simpa [jM,jL] using hy)
   have h0:x % 64+y % 64 < 64:=by simpa [yv] using hsum 0 (xA L)
   have htail:∀ l < L,xO (x / 64) l+xO (y / 64) l < 64:=fun l hl=>by
     simpa [yy] using hsum (l+1) (xw hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hdiv:(x+y) / 64=x / 64+y / 64:=by omega
   have hmod:(x+y) % 64=x % 64+y % 64:=by omega
   refine ⟨?_,fun l hl=>?_⟩
   · have:64^(L+1)=64*64^L:=by rw [jM,jL]
     omega
   · cases l with
     | zero=>rw [yv,yv,yv,hmod]
     | succ l=>rw [yy,yy,yy,hdiv]; exact hl_eq l (jN hl)
lemma xX:∀ (L x y:ℕ),x < 64^L->y < 64^L->
   (∀ l < L,xO y l<=xO x l)->
   x - y < 64^L∧∀ l < L,xO (x - y) l=xO x l - xO y l:=by
 intro L; induction L with
 | zero=>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
   intro x y hx hy hle
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hy':y / 64 < 64^L:=jS (by simpa [jM,jL] using hy)
   have h0:y % 64<=x % 64:=by simpa [yv] using hle 0 (xA L)
   have htail:∀ l < L,xO (y / 64) l<=xO (x / 64) l:=fun l hl=>by
     simpa [yy] using hle (l+1) (xw hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hge_div:y / 64<=x / 64:=by
     by_contra hlt
     have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
     have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,xO b l<=xO a l)->b<=a:=by
       intro k; induction k with
       | zero=>intro a b ha hb _; simp at ha hb; omega
       | succ k ihk=>
         intro a b ha hb h
         have ha':a / 64 < 64^k:=jS (by simpa [jM,jL] using ha)
         have hb':b / 64 < 64^k:=jS (by simpa [jM,jL] using hb)
         have hhd:b % 64<=a % 64:=by simpa [yv] using h 0 (xA k)
         have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl=>by simpa [yy] using h (l+1) (xw hl))
         omega
     exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
   have hdiv:(x - y) / 64=x / 64 - y / 64:=by omega
   have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
   refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
   cases l with
   | zero=>rw [yv,yv,yv,hmod]
   | succ l=>rw [yy,yy,yy,hdiv]; exact hl_eq l (jN hl)
lemma al (L:ℕ):xW L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold xW; rw [jM,jL]; omega
lemma qN (L l:ℕ) (hl:l < L):xO (xW L) l=32:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih=>
   unfold xW
   cases l with
   | zero=>rw [yv]; omega
   | succ l=>
     rw [yy]
     have hdiv:(32+64*xW L) / 64=xW L:=by omega
     rw [hdiv]; exact ih l (jN hl)
lemma yA:∀ (L x:ℕ),x < 64^L->
   (x&&&xW L=xW L↔∀ l < L,32<=xO x l):=by
 intro L; induction L with
 | zero=>
   intro x hx
   have hx0:x=0:=by simp at hx; omega
   subst hx0; simp [xW]
 | succ L ih=>
   intro x hx
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hsplit:∀ a b:ℕ,(a&&&b=b)↔(a % 64&&&b % 64=b % 64∧(a / 64)&&&(b / 64)=b / 64):=by
     intro a b
     constructor
     · intro h; constructor
       · apply X; intro r
         have h64:(64:ℕ)=2^6:=by decide
         rw [jy,h64,xf,xf]
         by_cases hr:r < 6
         · simp only [hr,decide_true,Bool.true_and]; rw [← jy,h]
         · simp [hr]
       · apply X; intro r
         have h64:(64:ℕ)=2^6:=by decide
         rw [jy,h64,xe,xe,← jy,h]
     · rintro ⟨hlo,hhi⟩
       apply X; intro r
       by_cases hr:r < 6
       · have h64:(64:ℕ)=2^6:=by decide
         have h1:=congrArg (fun n=>n.testBit r) hlo
         rw [jy,h64,xf,xf] at h1
         simp only [hr,decide_true,Bool.true_and] at h1
         rw [jy]; exact h1
       · have h64:(64:ℕ)=2^6:=by decide
         have hr':r=(r - 6)+6:=by omega
         have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
         rw [jy,h64,xe,xe] at h1
         rw [hr',jy]; exact h1
   rw [hsplit]
   unfold xW
   have hm:(32+64*xW L) % 64=32:=by omega
   have hd:(32+64*xW L) / 64=xW L:=by omega
   rw [hm,hd,ih (x / 64) hx']
   have hbit32:∀ v < 64,(v&&&32=32↔32<=v):=by decide
   rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
   constructor
   · rintro ⟨h0,htl⟩ l hl
     cases l with
     | zero=>rw [yv]; exact h0
     | succ l=>rw [yy]; exact htl l (jN hl)
   · intro h; exact ⟨by simpa [yv] using h 0 (xA L),
       fun l hl=>by simpa [yy] using h (l+1) (xw hl)⟩
lemma yD {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L:=
 lt_of_le_of_lt Nat.and_le_left hx
lemma yN {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
   have:(64:ℕ)=2^6:=by decide
   rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
lemma qh {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1∧((u|||v)=1->u=1∨v=1):=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>decide
lemma zN {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1∧((u&&&v)=1->u=1∧v=1):=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>decide
lemma qs {x y:ℕ} (hx:x<=1) (hy:y<=1):
   (x=0∧y=0->(x&&&y)=0∧x+y=0)∧
   (x=1∨y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma zO {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1):
   ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0∨aa=1) with rfl | rfl<;>rcases (by omega:ab=0∨ab=1) with rfl | rfl<;>
 rcases (by omega:ba=0∨ba=1) with rfl | rfl<;>rcases (by omega:bb=0∨bb=1) with rfl | rfl<;>decide
lemma qz {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1):
   ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0∨aa=1) with rfl | rfl<;>rcases (by omega:ab=0∨ab=1) with rfl | rfl<;>
 rcases (by omega:ba=0∨ba=1) with rfl | rfl<;>rcases (by omega:bb=0∨bb=1) with rfl | rfl<;>decide
lemma qt {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):
   ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma qF {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):
   ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma zv (K:ℕ) (xL:L0 (ℕ × ℕ))
   (hK:K<=15) (hLb:∀ p∈xL,1<=p.2∧p.2<=31):
   yK K xL < 64^xL.length∧
   ∀ l < xL.length,xO (yK K xL) l=32+K - (xL.getD l (0,0)).2:=by
 induction xL with
 | nil=>exact ⟨by simp [yK],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   have hp:=hLb p (by simp)
   obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (jK _ hq))
   have hval:32+K - p.2 < 64:=by omega
   unfold yK
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; omega
   · cases l with
     | zero=>rw [yv]; simp only [xt]; omega
     | succ l=>
       rw [yy]
       have hdiv:((32+K - p.2)+64*yK K xR) / 64=yK K xR:=by omega
       rw [hdiv]; simpa [xr] using hl_eq l (jN hl)
def vg (i j k:ℕ):ℕ:=
 if k=i then j else if k=j then i else k
lemma qA (i j k:ℕ):vg i j (vg i j k)=k:=by
 unfold vg
 by_cases h1:k=i
 · subst k; by_cases h2:j=i<;>simp [h2]
 · by_cases h2:k=j
   · subst k; simp [h1]
   · simp [h1,h2]
def yL (i j w:ℕ):ℕ:=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem qj (i j w k:ℕ):
   (yL i j w).testBit k=w.testBit (vg i j k):=by
 by_cases eqij:i=j
 · subst j; unfold yL vg; split_ifs<;>simp_all
 by_cases ki:k=i
 · subst k; simp only [vg,↓reduceIte]
   by_cases h:w.testBit i=w.testBit j
   · simp only [yL,h,↓reduceIte]
   · simp only [yL,h,↓reduceIte,jf,jz,
       Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 · subst k; simp only [vg,ki,↓reduceIte]
   by_cases h:w.testBit i=w.testBit j
   · simp only [yL,h,↓reduceIte]
   · simp only [yL,h,↓reduceIte,jf,jz,
       Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 · simp only [vg,ki,kj,↓reduceIte]
   unfold yL; split
   · rfl
   · simp [jf,
       Nat.testBit_two_pow_of_ne (Ne.symm ki),Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],w=>w
 | (i,j)::xs,w=>yL i j (permGateWord xs w)
def qf:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],k=>k
 | (i,j)::xs,k=>qf xs (vg i j k)
def vQ:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],k=>k
 | (i,j)::xs,k=>vg i j (vQ xs k)
lemma zM (xs:L0 (ℕ × ℕ)):∀ k,qf xs (vQ xs k)=k:=by
 induction xs with
 | nil=>intro k; rfl
 | cons p xs ih=>rcases p with ⟨i,j⟩; intro k; simp [qf,vQ,qA,ih]
theorem yE (xs:L0 (ℕ × ℕ)) (w k:ℕ):
   (permGateWord xs w).testBit k=w.testBit (qf xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih=>rcases p with ⟨i,j⟩; exact (qj i j _ k).trans (ih _)
theorem zU (xs:L0 (ℕ × ℕ)):Function.Injective (permGateWord xs):=by
 intro x y eq
 apply X; intro k
 have hk:=congrArg (fun z:ℕ=>z.testBit (vQ xs k)) eq
 rw [yE,yE,zM] at hk
 exact hk
theorem zT (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a&&&b)=permGateWord xs a&&&permGateWord xs b:=by
 apply X; intro j; simp only [yE,jy]
theorem qd (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a|||b)=permGateWord xs a|||permGateWord xs b:=by
 apply X; intro j; simp only [yE,jz]
theorem zV (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a^^^b)=permGateWord xs a^^^permGateWord xs b:=by
 apply X; intro j; simp only [yE,jf]
theorem zL (xs:L0 (ℕ × ℕ)):permGateWord xs 0=0:=by
 apply X; intro j; simp [yE]
def yl (M a b:ℕ):F0 ℕ:=({a&&&b,a|||b}:F0 ℕ).filter (fun z=>z≠0∧z≠M)
def yR (M a:ℕ):F0 ℕ:=({M^^^a}:F0 ℕ).filter (fun z=>z≠0∧z≠M)
theorem zm (xs:L0 (ℕ × ℕ)) (m g k t:ℕ) (s:F0 ℕ):
   yi (yl m) (yR m) g k t s->
   yi (yl (permGateWord xs m)) (yR (permGateWord xs m))
     (permGateWord xs g) k t (s.image (permGateWord xs)):=by
 let f:=permGateWord xs
 have fi:Function.Injective f:=zU xs
 have z0:f 0=0:=zL xs
 have proper {x:ℕ} (hn:x≠0∧x≠m):f x≠0∧f x≠f m:=
   ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing t s with
 | zero=>intro h; exact xd f h
 | succ k ih=>
   rintro (skip | ⟨a,ha,b,hb,ne,z,hz,ym⟩ | ⟨ht,a,ha,z,hz,ym⟩)
   · exact V (ih t s skip)
   · obtain ⟨member,pr⟩:=Y.mp hz
     refine G (V ⟨f a,xd f ha,f b,xd f hb,
       fun e=>ne (fi e),f z,Y.mpr ⟨?_,proper pr⟩,?_⟩)
     · rcases H.mp member with rfl | h
       · exact H.mpr (V (zT xs a b))
       · rcases N.mp h with rfl
         exact H.mpr (G (N.mpr (qd xs a b)))
     · simpa only [Finset.image_insert] using ih t _ ym
   · obtain ⟨member,pr⟩:=Y.mp hz
     refine G (G ⟨ht,f a,xd f ha,f z,
       Y.mpr ⟨?_,proper pr⟩,?_⟩)
     · rcases N.mp member with rfl
       exact N.mpr (zV xs m a)
     · simpa only [Finset.image_insert] using ih (t - 1) _ ym
theorem vK (xs:L0 (ℕ × ℕ)) (xM:ℕ) (avM:ℕ->F0 ℕ)
   {src dst k t:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:¬ yi (yl src) (yR src) (xM&&&src) k t (avM src)):
   ¬ yi (yl dst) (yR dst) (xM&&&dst) k t (avM dst):=by
 intro witness
 have transferred:=zm xs dst (xM&&&dst) k t (avM dst) witness
 rw [maskOK,goalOK,inputsOK] at transferred
 exact lower transferred
def inAvailM (M:ℕ) (av:F0 ℕ) (x:ℕ):Prop:=x=0∨x=M∨x∈av
lemma zP (M a b:ℕ):yl M a b=yl M b a:=by
 simp [yl,jr,jn,xu]
lemma yq (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply X; intro r; simp only [jy]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma yk (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply X; intro r; simp only [jy,jz]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma vc {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply X; intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [jy,jf] at hm ⊢
 revert hm; cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma yJ {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply X; intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [jy,jz] at hm ⊢
 revert hm; cases x.testBit r<;>cases M.testBit r<;>simp
lemma vD {M M':ℕ} (av:F0 ℕ) {a b z:ℕ}
   (ha:inAvailM M' av (a&&&M')) (hb:inAvailM M' av (b&&&M'))
   (hz:z∈yl M a b):
   inAvailM M' av (z&&&M')∨
   (∃ a'∈av,∃ b'∈av,a'≠b'∧(z&&&M')∈yl M' a' b'):=by
 simp only [yl,Y,H,N] at hz
 by_cases h0:z&&&M'=0
 · exact V (V h0)
 · by_cases h1:z&&&M'=M'
   · exact V (G (V h1))
   · rcases hz.1 with rfl | rfl
     · rw [yq] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · simp [ha0] at h0
       · left; rw [ha1,jr,yq]; simpa [jB] using hb
       · rcases hb with hb0 | hb1 | hbm
         · simp [hb0] at h0
         · left; rw [hb1,jF,jB]; exact G (G ham)
         · by_cases he:a&&&M'=b&&&M'
           · left; rw [he,jB]; exact G (G hbm)
           · exact G ⟨a&&&M',ham,b&&&M',hbm,he,
               Y.mpr ⟨by simp,h0,h1⟩⟩
     · rw [yk] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · left; rw [ha0,xF]; exact hb
       · rw [ha1,jn,yJ (by rw [jF,jB])] at h1
         exact absurd rfl h1
       · rcases hb with hb0 | hb1 | hbm
         · left; rw [hb0,xp]; exact G (G ham)
         · rw [hb1,yJ (by rw [jF,jB])] at h1
           exact absurd rfl h1
         · by_cases he:a&&&M'=b&&&M'
           · left; rw [he,Nat.or_self]; exact G (G hbm)
           · exact G ⟨a&&&M',ham,b&&&M',hbm,he,
               Y.mpr ⟨by simp,h0,h1⟩⟩
lemma vE {M M':ℕ} (hsub:M'&&&M=M') (av:F0 ℕ) {a z:ℕ}
   (ha:inAvailM M' av (a&&&M')) (hz:z∈yR M a):
   inAvailM M' av (z&&&M')∨(∃ a'∈av,(z&&&M')∈yR M' a'):=by
 simp only [yR,Y,N] at hz
 rcases hz with ⟨rfl,_⟩
 rw [vc hsub]
 rcases ha with ha0 | ha1 | ham
 · left; right; left; simp [ha0]
 · left; left; simp [ha1]
 · by_cases h0:M'^^^(a&&&M')=0
   · exact V (V h0)
   · by_cases h1:M'^^^(a&&&M')=M'
     · exact V (G (V h1))
     · exact G ⟨a&&&M',ham,Y.mpr ⟨jO _,h0,h1⟩⟩
def xU (M' w:ℕ):B0:=decide (w&&&M'=0∨w&&&M'=M')
lemma yf (M' w:ℕ):xU M' w=true↔(w&&&M'=0∨w&&&M'=M'):=by
 unfold xU; simp
theorem vO {M M' xK:ℕ} (hsub:M'&&&M=M')
   (ht0:xK&&&M'≠0) (ht1:xK&&&M'≠M'):
   ∀ (zs:L0 (B0 × ℕ)) (t:ℕ) (s:F0 ℕ) (av:F0 ℕ),
     xT (yl M) (yR M) xK zs t s->
     (∀ w∈s,inAvailM M' av (w&&&M'))->
     ∃ m,m+(s.filter (fun w=>xU M' w=true)).card<=zs.length∧
       yi (yl M') (yR M') (xK&&&M') m t av:=by
 intro zs; induction zs with
 | nil=>
   intro t s av htr yw
   change s={xK} at htr; subst htr
   have hnf:xU M' xK=false:=by
     cases h:xU M' xK
     · rfl
     · rcases (yf M' xK).mp h with h0 | h1
       · exact absurd h0 ht0
       · exact absurd h1 ht1
   have hfc:({xK}:F0 ℕ).filter (fun w=>xU M' w=true)=∅:=by
     ext x; simp only [Y,N,Finset.notMem_empty,iff_false,not_and]
     rintro rfl; simp [hnf]
   refine ⟨0,by simp [hfc],?_⟩
   rcases yw xK (jO _) with h0 | h1 | hm
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hm
 | cons p zs ih=>
   rcases p with ⟨vh,z⟩
   intro t s av htr yw
   cases vh with
   | false=>
     rcases htr with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hinv_rest:∀ w∈xR,inAvailM M' av (w&&&M'):=fun w hw=>
       yw w (hs ▸ jj _ hw)
     have ha_mem:a∈s:=hs ▸ jx _ (by simp)
     have hb_mem:b∈s:=hs ▸ jx _ (by simp)
     have ha_inv:=yw a ha_mem
     have hb_inv:=yw b hb_mem
     have hcard_s:(s.filter (fun w=>xU M' w=true)).card<=
         (xR.filter (fun w=>xU M' w=true)).card+
         (if xU M' a=true then 1 else 0)+(if xU M' b=true then 1 else 0):=by
       rw [hs,Finset.filter_union]
       have hu:=jC (({a,b}:F0 ℕ).filter (fun w=>xU M' w=true))
         (xR.filter (fun w=>xU M' w=true))
       have hpair:(({a,b}:F0 ℕ).filter (fun w=>xU M' w=true)).card<=
           (if xU M' a=true then 1 else 0)+(if xU M' b=true then 1 else 0):=by
         rw [xl,Finset.filter_singleton]
         split_ifs
         · exact le_trans (jG _ _) (by simp)
         · simp
         · simp
         · simp
       omega
     have hcard_s':((insert z xR).filter (fun w=>xU M' w=true)).card=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' z=true then 1 else 0):=by
       rw [xl]
       split_ifs with hf
       · rw [O (fun hm=>hzr (Y.mp hm).1)]
       · simp
     have hboth_flat:xU M' a=true->xU M' b=true->xU M' z=true:=by
       intro hfa hfb
       rw [yf] at hfa hfb ⊢
       simp only [yl,Y,H,N] at hz
       rcases hz.1 with rfl | rfl
       · rw [yq]; rcases hfa with h1 | h1<;>rcases hfb with h2 | h2<;>simp [h1,h2]
       · rw [yk]; rcases hfa with h1 | h1<;>rcases hfb with h2 | h2<;>simp [h1,h2]
     by_cases htriv:xU M' a=true∨xU M' b=true∨xU M' z=true
     · have hz_in:inAvailM M' av (z&&&M'):=by
         rcases htriv with hfa | hfb | hfz
         · rcases (yf M' a).mp hfa with h0 | h1
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h0]; left; simp
             · rw [yk,h0,xF]; exact hb_inv
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h1,jr,jF,jB]; exact hb_inv
             · rw [yk,h1,jn,yJ (by rw [jF,jB])]; right; left; rfl
         · rcases (yf M' b).mp hfb with h0 | h1
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h0]; left; simp
             · rw [yk,h0,xp]; exact ha_inv
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h1,jF,jB]; exact ha_inv
             · rw [yk,h1,yJ (by rw [jF,jB])]; right; left; rfl
         · rcases (yf M' z).mp hfz with h0 | h1
           · exact V h0
           · exact G (V h1)
       have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
         (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',hm',hb'⟩:=ih t (insert z xR) av htl hinv'
       refine ⟨m',?_,hb'⟩
       simp only [ja]
       cases hfa:xU M' a<;>cases hfb:xU M' b
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · have hfz:=hboth_flat hfa hfb
         simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
     · push Not at htriv
       obtain ⟨hfa,hfb,hfz⟩:=htriv
       have hfa':xU M' a=false:=xz.mpr hfa
       have hfb':xU M' b=false:=xz.mpr hfb
       have hfz':xU M' z=false:=xz.mpr hfz
       simp only [hfa',hfb',hfz',J,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
       rcases vD av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
           (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',hm',hbm'⟩:=ih t (insert z xR) av htl hinv'
         exact ⟨m',by simp only [ja]; omega,hbm'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
           intro w hw; rcases H.mp hw with rfl | hw'
           · exact G (G (jl _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact V h0
             · exact G (V h1)
             · exact G (G (jp hm))
         obtain ⟨m',hm',hbm'⟩:=ih t (insert z xR) (insert (z&&&M') av) htl hinv'
         exact ⟨m'+1,by simp only [ja]; omega,
           G (V ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
   | true=>
     rcases htr with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hinv_rest:∀ w∈xR,inAvailM M' av (w&&&M'):=fun w hw=>
       yw w (hs ▸ jj _ hw)
     have ha_mem:a∈s:=hs ▸ jx _ (by simp)
     have ha_inv:=yw a ha_mem
     have hzeq:z=M^^^a:=N.mp (Y.mp hz).1
     have hflat_eq:xU M' z=xU M' a:=by
       rw [hzeq,Bool.eq_iff_iff,yf,yf,vc hsub]
       constructor
       · rintro (h0 | h1)
         · right; have:=congrArg (M'^^^·) h0; simpa [← xo] using this
         · left; have:=congrArg (M'^^^·) h1; simpa [← xo] using this
       · rintro (h0 | h1)
         · right; simp [h0]
         · left; simp [h1]
     have hcard_s:(s.filter (fun w=>xU M' w=true)).card<=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' a=true then 1 else 0):=by
       rw [hs,Finset.filter_union,Finset.filter_singleton]
       have hu:=jC (if xU M' a=true then {a} else ∅)
         (xR.filter (fun w=>xU M' w=true))
       split_ifs at hu ⊢<;>simp only [jk,Finset.card_empty] at hu<;>omega
     have hcard_s':((insert z xR).filter (fun w=>xU M' w=true)).card=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' a=true then 1 else 0):=by
       rw [xl,hflat_eq]
       split_ifs with hf
       · rw [O (fun hm=>hzr (Y.mp hm).1)]
       · simp
     by_cases hfa:xU M' a=true
     · have hz_in:inAvailM M' av (z&&&M'):=by
         rcases (yf M' z).mp (hflat_eq ▸ hfa) with h0 | h1
         · exact V h0
         · exact G (V h1)
       have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
         (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) av htl hinv'
       exact ⟨m',by simp only [ja]; omega,buildT_mono_t hb' (by omega)⟩
     · rcases vE hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
           (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) av htl hinv'
         exact ⟨m',by simp only [ja]; omega,buildT_mono_t hb' (by omega)⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
           intro w hw; rcases H.mp hw with rfl | hw'
           · exact G (G (jl _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact V h0
             · exact G (V h1)
             · exact G (G (jp hm))
         obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) (insert (z&&&M') av) htl hinv'
         exact ⟨m'+1,by simp only [ja]; omega,
           G (G ⟨ht,a',ha',z&&&M',hz',hb'⟩)⟩
def enc:L0 B0->ℕ
 | []=>0
 | b::l=>b.toNat+2*enc l
theorem zq (l:L0 B0) (i:ℕ):(enc l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [enc]
 | cons b l ih=>
   cases i with
   | zero=>simp only [enc,Nat.testBit_zero,xt]; cases b<;>simp
   | succ i=>
     rw [Nat.testBit_add_one,xr,← ih i]
     congr 1; simp only [enc]; cases b
     · simp
     · simp; omega
def zS (xJ:L0 (ℕ × ℕ)) (w:ℕ):ℕ:=enc (xJ.map fun pq=>w.testBit pq.1)
def zQ (xJ:L0 (ℕ × ℕ)) (w:ℕ):ℕ:=enc (xJ.map fun pq=>w.testBit pq.2)
lemma zn {α:Type} (l:L0 α) (f:α->B0) (r:ℕ):
   (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [jh,List.getElem?_map]
 by_cases h:r < l.length
 · simp [h]
 · simp [h]
lemma yh (xJ:L0 (ℕ × ℕ)) (w r:ℕ):
   (zS xJ w).testBit r=if h:r < xJ.length then w.testBit xJ[r].1 else false:=by
 rw [zS,zq,zn]
lemma yg (xJ:L0 (ℕ × ℕ)) (w r:ℕ):
   (zQ xJ w).testBit r=if h:r < xJ.length then w.testBit xJ[r].2 else false:=by
 rw [zQ,zq,zn]
lemma ag (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zS xJ (a&&&b)=zS xJ a&&&zS xJ b:=by
 apply X; intro r; rw [jy,yh,yh,yh]
 split_ifs<;>simp
lemma aD (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zS xJ (a|||b)=zS xJ a|||zS xJ b:=by
 apply X; intro r; rw [jz,yh,yh,yh]
 split_ifs<;>simp
lemma ae (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zQ xJ (a&&&b)=zQ xJ a&&&zQ xJ b:=by
 apply X; intro r; rw [jy,yg,yg,yg]
 split_ifs<;>simp
lemma aA (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zQ xJ (a|||b)=zQ xJ a|||zQ xJ b:=by
 apply X; intro r; rw [jz,yg,yg,yg]
 split_ifs<;>simp
lemma ah {M:ℕ} {xJ:L0 (ℕ × ℕ)} (hM:∀ pq∈xJ,M.testBit pq.1=true) (a:ℕ):
   zS xJ (M^^^a)=(2^xJ.length - 1)^^^zS xJ a:=by
 apply X; intro r
 rw [jf,ji,yh,yh]
 by_cases hr:r < xJ.length
 · simp [hr,jf,hM _ (ju hr)]
 · simp [hr]
lemma af {M:ℕ} {xJ:L0 (ℕ × ℕ)} (hM:∀ pq∈xJ,M.testBit pq.2=true) (a:ℕ):
   zQ xJ (M^^^a)=(2^xJ.length - 1)^^^zQ xJ a:=by
 apply X; intro r
 rw [jf,ji,yg,yg]
 by_cases hr:r < xJ.length
 · simp [hr,jf,hM _ (ju hr)]
 · simp [hr]
def zf (M xK:ℕ) (cells:L0 ℕ):L0 (ℕ × ℕ):=
 (cells.filter fun b=>M.testBit b&&xK.testBit b).flatMap fun p=>
   (cells.filter fun b=>M.testBit b&&!xK.testBit b).map fun q=>(p,q)
lemma qB (M xK:ℕ) (cells:L0 ℕ):
   ∀ pq∈zf M xK cells,
     M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=by
 intro pq hpq
 simp only [zf,List.mem_flatMap,jA,xg,xk,xh] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end PackedAndPerm
section UnifiedFastEval
structure W where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure St where
 ls:ℕ
 nt:B0
 pz:ℕ
 ws:L0 W
 deriving DecidableEq
def st (n:ℕ) (f:ℕ->B0):B0:=
 xI (motive:=fun _=>B0) (f 0) (fun m _=>f (jc m)) n
def stT {α:Type} (n:ℕ) (f:ℕ->α):α:=
 xI (motive:=fun _=>α) (f 0) (fun m _=>f (jc m)) n
def orB (x y:B0):B0:=Z (motive:=fun _=>B0) y true x
def qv (ls a b s:ℕ):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0)
       (Z (motive:=fun _=>B0) true false (jD s ls))
       true (F b ls))
     true (F a ls))
   true (F ls 0)
def zA (ls a s:ℕ):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0) true false (jD s ls))
     true (F a ls))
   true (F ls 0)
def yO (d:B0) (w:W):ℕ:=Z (motive:=fun _=>ℕ) w.s0 w.s1 d
def yj (d:B0) (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun w _ ih=>I (yO d w) ih) ws
def vd (m60:ℕ) (ws:L0 W):ℕ->ℕ->B0:=
 jR (motive:=fun _=>ℕ->ℕ->B0)
   (fun r0 sA=>F (I r0 sA) m60)
   (fun w tl ih=>
     stT (U w.hi w.s1) (fun wA=>
     stT (yj true tl) (fun suf=>
     fun r0 sA=>
       Z (motive:=fun _=>B0)
         (st (I r0 w.s0) (fun r1=>
          st (I sA wA) (fun s1=>
            Z (motive:=fun _=>B0)
              (Z (motive:=fun _=>B0)
                (orB
                  (Z (motive:=fun _=>B0) false (ih r1 sA) (F (I (I r1 sA) suf) m60))
                  (Z (motive:=fun _=>B0) false (ih r0 s1) (F (I (I r0 s1) suf) m60)))
                (Z (motive:=fun _=>B0) false (ih r1 sA) (F (I (I r1 sA) suf) m60))
                (F s1 sA))
              (Z (motive:=fun _=>B0) false (ih r0 s1) (F (I (I r0 s1) suf) m60))
              (F r1 r0))))
         true (F (I r0 sA) m60))))
   ws
def vI (m60:ℕ) (ws:L0 W):B0:=
 Z (motive:=fun _=>B0) (vd m60 ws 0 0) true (F (yj false ws) m60)
def aJ (z:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun x _ ih=>Z (motive:=fun _=>B0) ih true (F z x.tt)) ws
def yQ (xZ z:ℕ) (ws:L0 W):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0) true false (aJ z ws))
     false (F z xZ))
   false (F z 0)
def ao (xs acc:L0 W) (k:L0 W->B0):B0:=
 jR (motive:=fun _=>L0 W->B0) (fun acc=>k acc)
   (fun x _ ih acc=>ih (x::acc)) xs acc
def ze (xK:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0) (F a.tt xK) (fun _ _ _=>false) t) ws
def vb (nt:B0) (xK ngoal:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0)
     (orB (F a.tt xK) (Z (motive:=fun _=>B0) false (F a.tt ngoal) nt))
     (fun b t2 _=>jR (motive:=fun _=>B0)
       (orB (F (U a.tt b.tt) xK) (F (I a.tt b.tt) xK))
       (fun _ _ _=>false) t2)
     t)
   ws
def vm (nt:B0) (xZ xK ngoal:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0)
     (orB (F a.tt xK) (Z (motive:=fun _=>B0) false (F a.tt ngoal) nt))
     (fun b t2 _=>jR (motive:=fun _=>B0)
       (st (U a.tt b.tt) fun ab=>
        st (I a.tt b.tt) fun aob=>
          orB (F a.tt xK)
          (orB (F b.tt xK)
          (orB (F ab xK)
          (orB (F aob xK)
            (Z (motive:=fun _=>B0) false
              (orB (F ab ngoal)
              (orB (F aob ngoal)
                (st (jH xZ a.tt) fun na=>
                 st (jH xZ b.tt) fun nb=>
                   orB (F (U na b.tt) xK)
                   (orB (F (I na b.tt) xK)
                   (orB (F (U a.tt nb) xK)
                        (F (I a.tt nb) xK)))))) nt)))))
       (fun c t3 _=>jR (motive:=fun _=>B0)
         (st (U a.tt b.tt) fun ab=>
          st (I a.tt b.tt) fun aob=>
            orB (F a.tt xK)
            (orB (F b.tt xK)
            (orB (F c.tt xK)
            (orB (F (U ab c.tt) xK)
            (orB (F (I aob c.tt) xK)
            (orB (F (I ab c.tt) xK)
            (orB (F (U aob c.tt) xK)
            (orB (F (I (U a.tt c.tt) b.tt) xK)
            (orB (F (U (I a.tt c.tt) b.tt) xK)
            (orB (F (I (U b.tt c.tt) a.tt) xK)
                 (F (U (I b.tt c.tt) a.tt) xK)))))))))))
         (fun _ _ _=>false) t3)
       t2)
     t)
   ws
def aC (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun _ _ ih=>jc ih) ws
def vu (m60:ℕ) (vY vX:B0) (ym:ℕ->B0->ℕ->L0 W->B0)
   (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0) (ym ls nt pz c)
     (Z (motive:=fun _=>B0) false (ym ls nt pz c) (vI m60 c)) vX)
   (Z (motive:=fun _=>B0) false (ym ls nt pz c) (F (yj false c) m60))
   vY
def qY (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a b:W) (sa sb yV:ℕ) (pre mid xY:L0 W) (yd:B0):B0:=
 st (Z (motive:=fun _=>ℕ) (U a.tt b.tt) (I a.tt b.tt) yd) fun tt=>
   Z (motive:=fun _=>B0) false
     (st (Z (motive:=fun _=>ℕ) (I a.a b.a) (U a.a b.a) yd) fun x=>
      st (Z (motive:=fun _=>ℕ) (U a.b b.b) (I a.b b.b) yd) fun y=>
      st (I x y) fun zc=>
      st (js (xG pz (U a.c b.c)) zc) fun pz0=>
        Z (motive:=fun _=>B0) false
          (Z (motive:=fun _=>B0) false
            (st (Z (motive:=fun _=>ℕ) (U a.lo b.lo) (I a.lo b.lo) yd) fun zlo=>
             st (Z (motive:=fun _=>ℕ) (U a.hi b.hi) (I a.hi b.hi) yd) fun zhi=>
             st (jH zlo zhi) fun zs1=>
             st (U zlo zs1) fun zs0=>
             st (I (I yV (yj d xY)) (Z (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ=>
              ao mid xY fun m=>ao pre m fun r=>
                orB
                  (Z (motive:=fun _=>B0) false
                    (Z (motive:=fun _=>B0) false
                      (vu m60 false (Z (motive:=fun _=>B0) false (F sz xN) d) ym tt nt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
                      (F baseZ m60))
                    (jD (js sz 1) xN))
                (orB
                  (Z (motive:=fun _=>B0) false
                    (st (js pz0 a.c) fun pza=>
                      Z (motive:=fun _=>B0) false
                        (Z (motive:=fun _=>B0) false
                          (vu m60 (Z (motive:=fun _=>B0) false (F sz xN) d) (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) ym tt nt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
                          (F (I baseZ sa) m60))
                        (F (U pza xQ) xQ))
                    (jD sz xN))
                (orB
                  (Z (motive:=fun _=>B0) false
                    (st (js pz0 b.c) fun pzb=>
                      Z (motive:=fun _=>B0) false
                        (Z (motive:=fun _=>B0) false
                          (vu m60 (Z (motive:=fun _=>B0) false (F sz xN) d) (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) ym tt nt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
                          (F (I baseZ sb) m60))
                        (F (U pzb xQ) xQ))
                    (jD sz xN))
                  (Z (motive:=fun _=>B0) false
                    (st (js (js pz0 a.c) b.c) fun pzab=>
                      Z (motive:=fun _=>B0) false
                        (vu m60 (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) (Z (motive:=fun _=>B0) false (F (jc (jc sz)) xN) d) ym tt nt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
                        (F (U pzab xQ) xQ))
                    (jD (jc sz) xN)))))
            (yQ xZ tt ws))
          (F (U pz0 xQ) xQ))
     (qv ls a.tt b.tt tt)
def qD (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a:W) (sa:ℕ) (pre:L0 W) (rem mid:L0 W) (yV:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun b xY ih mid yV=>
     st (yO d b) fun sb=>
       Z (motive:=fun _=>B0)
         (Z (motive:=fun _=>B0) (ih (b::mid) (I yV sb)) true
           (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY true))
         true
         (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY false))
   rem mid yV
def qg (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (rem pre:L0 W) (ya:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun a xR ih pre ya=>
     st (yO d a) fun sa=>
       Z (motive:=fun _=>B0) (ih (a::pre) (I ya sa)) true
         (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xR [] ya))
   rem pre ya
def aG (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a:W) (ya:ℕ) (pre xY:L0 W):B0:=
 st (jH xZ a.tt) fun tt=>
   Z (motive:=fun _=>B0) false
     (st (js pz a.c) fun pz0=>
       Z (motive:=fun _=>B0) false
         (Z (motive:=fun _=>B0) false
           (st (jH m60 a.lo) fun zlo=>
            st (jH m60 a.hi) fun zhi=>
            st (U a.hi a.s1) fun zs0=>
            st (I (I ya (yj true xY)) a.s1) fun baseZ=>
             ao pre xY fun r=>
               orB
                 (Z (motive:=fun _=>B0) false
                   (Z (motive:=fun _=>B0) false
                     (vu m60
                       (Z (motive:=fun _=>B0) true (F sz xN) xS)
                       (Z (motive:=fun _=>B0) false (F (jc sz) xN) xS)
                       ym tt xS pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
                     (F baseZ m60))
                   (jD sz xN))
                 (Z (motive:=fun _=>B0) false
                   (st (js pz0 a.c) fun pza=>
                     Z (motive:=fun _=>B0) false
                       (vu m60
                         (Z (motive:=fun _=>B0) true (F (jc sz) xN) xS)
                         (Z (motive:=fun _=>B0) false (F (jc (jc sz)) xN) xS)
                         ym tt xS pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
                       (F (U pza xQ) xQ))
                   (jD (jc sz) xN)))
           (yQ xZ tt ws))
         (F (U pz0 xQ) xQ))
     (zA ls a.tt tt)
def aL (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (rem pre:L0 W) (ya:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun a xY ih pre ya=>
     Z (motive:=fun _=>B0) (ih (a::pre) (I ya a.s1)) true
       (aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY))
   rem pre ya
def qL (xS:B0) (xZ xK m60 xQ:ℕ) (nk:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ls:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W):B0:=
 st (aC ws) fun sz=>
   st (jc nk) fun xN=>
     orB (ze xK ws)
       (Z (motive:=fun _=>B0)
         (Z (motive:=fun _=>B0) false (qg xZ m60 xQ false xN sz ls false pz ym ws ws [] 0)
           (F (yj false ws) m60))
         (Z (motive:=fun _=>B0)
           (orB (qg xZ m60 xQ true xN sz ls true pz ym ws ws [] 0)
                (aL xS xZ m60 xQ xN sz ls pz ym ws ws [] 0))
           (Z (motive:=fun _=>B0) false (qg xZ m60 xQ false xN sz ls true pz ym ws ws [] 0)
             (F (yj false ws) m60))
           (F sz (jc xN)))
         nt)
def noptF (xS:B0) (xZ xK ngoal m60 xQ:ℕ):ℕ->ℕ->B0->ℕ->L0 W->B0:=
 xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
   (fun _ _ _ ws=>ze xK ws)
   (fun k ih=>
     xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
       (fun _ nt _ ws=>vb nt xK ngoal ws)
       (fun k1 _=>
         xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
           (fun _ nt _ ws=>vm nt xZ xK ngoal ws)
           (fun k2 _=>qL xS xZ xK m60 xQ (jc (jc k2)) ih)
           k1)
       k)
def sumC (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun x _ ih=>xG x.c ih) ws
def okRoot (m60 xQ binit k:ℕ) (l:L0 W):B0:=
 !l.isEmpty&&jD l.length (k+1)&&
 F (U (js binit (sumC l)) xQ) xQ&&
 F (yj (!F l.length (k+1)) l) m60&&
 (if F l.length k then vI m60 l else true)
theorem all_first {β:Type} (L:L0 β) (f:β->B0) (c:ℕ)
   (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2]; rfl
theorem all_next {β:Type} (L:L0 β) (f:β->B0) (s c:ℕ)
   (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):
   (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2']; rfl
theorem ball_nil {α:Type} {P:α->Prop}:∀ x∈([]:L0 α),P x:=fun _ h=>nomatch h
theorem ball_cons {α:Type} {P:α->Prop} {a:α} {l:L0 α} (ha:P a) (hl:∀ x∈l,P x):
   ∀ x∈a::l,P x:=fun _ h=>(je.mp h).elim (fun e=>e ▸ ha) (hl _)
def qr (pre mid xY:L0 W):L0 W:=pre.reverse++(mid.reverse++xY)
def vv (m60:ℕ) (vY vX:B0) (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):L0 St:=
 if vY then (if F (yj false c) m60 then [⟨ls,nt,pz,c⟩] else [])
 else if vX then (if vI m60 c then [⟨ls,nt,pz,c⟩] else [])
 else [⟨ls,nt,pz,c⟩]
def yT (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W)
   (a b:W) (sa sb yV:ℕ) (r xY:L0 W) (yd:B0):L0 St:=
 let tt:=if yd then I a.tt b.tt else U a.tt b.tt
 if !qv ls a.tt b.tt tt then [] else
 let x:=if yd then U a.a b.a else I a.a b.a
 let y:=if yd then I a.b b.b else U a.b b.b
 let zc:=I x y
 let pz0:=js (xG pz (U a.c b.c)) zc
 if !F (U pz0 xQ) xQ then [] else
 if !yQ xZ tt ws then [] else
 let zlo:=if yd then I a.lo b.lo else U a.lo b.lo
 let zhi:=if yd then I a.hi b.hi else U a.hi b.hi
 let zs1:=jH zlo zhi
 let zs0:=U zlo zs1
 let nw:W:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=I (I yV (yj d xY)) (if d then zs1 else zs0)
 (if jD (js sz 1) xN&&F baseZ m60
  then vv m60 false (d&&F sz xN) tt nt pz0 (nw::r) else [])++
 (let pza:=js pz0 a.c
  if jD sz xN&&F (U pza xQ) xQ&&F (I baseZ sa) m60
  then vv m60 (d&&F sz xN) (d&&F (jc sz) xN) tt nt pza (nw::a::r) else [])++
 (let pzb:=js pz0 b.c
  if jD sz xN&&F (U pzb xQ) xQ&&F (I baseZ sb) m60
  then vv m60 (d&&F sz xN) (d&&F (jc sz) xN) tt nt pzb (nw::b::r) else [])++
 (let pzab:=js (js pz0 a.c) b.c
  if jD (jc sz) xN&&F (U pzab xQ) xQ
  then vv m60 (d&&F (jc sz) xN) (d&&F (jc (jc sz)) xN) tt nt pzab (nw::a::b::r) else [])
def yZ (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ws:L0 W) (a:W) (sa:ℕ) (pre:L0 W):L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | b::xY,mid,yV=>
   let sb:=yO d b
   let r:=qr pre mid xY
   yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV r xY false++
   yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV r xY true++
   yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre xY (b::mid) (I yV sb)
def yC (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ws:L0 W):L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | a::xR,pre,ya=>
   let sa:=yO d a
   yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre xR [] ya++
   yC xZ m60 xQ d xN sz ls nt pz ws xR (a::pre) (I ya sa)
def vp (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ) (ws:L0 W)
   (a:W) (ya:ℕ) (r xY:L0 W):L0 St:=
 let tt:=jH xZ a.tt
 if !zA ls a.tt tt then [] else
 let pz0:=js pz a.c
 if !F (U pz0 xQ) xQ then [] else
 if !yQ xZ tt ws then [] else
 let zlo:=jH m60 a.lo
 let zhi:=jH m60 a.hi
 let zs0:=U a.hi a.s1
 let nw:W:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=I (I ya (yj true xY)) a.s1
 (if jD sz xN&&F baseZ m60
  then vv m60 (!xS||F sz xN) (xS&&F (jc sz) xN) tt xS pz0 (nw::r) else [])++
 (let pza:=js pz0 a.c
  if jD (jc sz) xN&&F (U pza xQ) xQ
  then vv m60 (!xS||F (jc sz) xN) (xS&&F (jc (jc sz)) xN) tt xS pza (nw::a::r) else [])
def zH (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ) (ws:L0 W):
   L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | a::xY,pre,ya=>
   vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY++
   zH xS xZ m60 xQ xN sz ls pz ws xY (a::pre) (I ya a.s1)
def kidsL (xS:B0) (xZ m60 xQ:ℕ) (nk:ℕ) (st0:St):L0 St:=
 let sz:=aC st0.ws
 let xN:=jc nk
 if !st0.nt then
   if F (yj false st0.ws) m60 then yC xZ m60 xQ false xN sz st0.ls false st0.pz st0.ws st0.ws [] 0 else []
 else if F sz (jc xN) then
   if F (yj false st0.ws) m60 then yC xZ m60 xQ false xN sz st0.ls true st0.pz st0.ws st0.ws [] 0 else []
 else
   yC xZ m60 xQ true xN sz st0.ls true st0.pz st0.ws st0.ws [] 0++
   zH xS xZ m60 xQ xN sz st0.ls st0.pz st0.ws st0.ws [] 0
def vj (tt:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (m,_)::xR=>(if F (U tt m) 0 then 1 else 0)+64*vj tt xR
def vx (tt:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (m,_)::xR=>(if F (U tt m) m then 1 else 0)+64*vx tt xR
def mkW (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:ℕ):W:=
 let lo:=zS xJ w
 let hi:=zQ xJ w
 let s1:=jH lo hi
 let s0:=U lo s1
 let a:=vj w xL
 let b:=vx w xL
 ⟨w,lo,hi,s0,s1,a,b,I a b⟩
def qk:L0 ℕ->L0 ℕ->L0 ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then qk xs acc else qk xs (x::acc)
def mkInpw (NM:ℕ) (yz:L0 ℕ) (M xK:ℕ) (xL:L0 (ℕ × ℕ)):L0 W:=
 let xJ:=zf M xK (xH NM)
 let raw:=(yz.map (fun x=>U x M)).filter (fun y=>!F y 0&&!F y M)
 (qk raw []).map (mkW xJ xL)
def qO (M:ℕ) (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:W):B0:=
 F (U w.tt M) w.tt&&!F w.tt 0&&!F w.tt M&&
 F w.lo (zS xJ w.tt)&&F w.hi (zQ xJ w.tt)&&
 F w.s1 (jH w.lo w.hi)&&F w.s0 (U w.lo w.s1)&&
 F w.a (vj w.tt xL)&&F w.b (vx w.tt xL)&&
 F w.c (I w.a w.b)
def checkNode (NM xP xM:ℕ) (yz:L0 ℕ)
   (M xK ngoal m60 xQ binit K:ℕ) (xL:L0 (ℕ × ℕ)) (inpw:L0 W):B0:=
 let xJ:=zf M xK (xH NM)
 F (U M xP) M&&
 F xK (U xM M)&&!F xK 0&&!F xK M&&
 F ngoal (jH M xK)&&
 F m60 (ai xJ.length)&&
 F xQ (xW xL.length)&&
 F binit (yK K xL)&&
 jD K 15&&
 xL.all (fun p=>F (U p.1 M) p.1&&
   !F (U xM p.1) 0&&!F (U xM p.1) p.1&&
   jD 1 p.2&&jD p.2 31)&&
 decide (inpw.map W.tt).Nodup&&
 inpw.all (qO M xJ xL)&&
 yz.all (fun x=>let y:=U x M; F y 0||F y M||(inpw.map W.tt).contains y)&&
 inpw.all (fun w=>(yz.map (fun x=>U x M)).contains w.tt)
def SubRefute (xM:ℕ) (avM:ℕ->F0 ℕ) (M k:ℕ):Prop:=
 ¬ yi (yl M) (yR M) (xM&&&M) k k (avM M)
def SubRefute1 (xM:ℕ) (avM:ℕ->F0 ℕ) (M k:ℕ):Prop:=
 ¬ yi (yl M) (yR M) (xM&&&M) k 1 (avM M)
theorem SubRefute.to_1not {xM:ℕ} {avM:ℕ->F0 ℕ} {M k:ℕ}
   (hk:1<=k) (h:SubRefute xM avM M k):SubRefute1 xM avM M k:=
 fun hb=>h (buildT_mono_t hb hk)
theorem permSubRefuteBy (xs:L0 (ℕ × ℕ)) {xM:ℕ} {avM:ℕ->F0 ℕ}
   {src dst k:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:SubRefute xM avM src k):SubRefute xM avM dst k:=
 vK xs xM avM maskOK goalOK inputsOK lower
theorem permSubRefute1By (xs:L0 (ℕ × ℕ)) {xM:ℕ} {avM:ℕ->F0 ℕ}
   {src dst k:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:SubRefute1 xM avM src k):SubRefute1 xM avM dst k:=
 vK xs xM avM maskOK goalOK inputsOK lower
theorem ax {α:Type} {f:α->B0} {L:L0 α}
   (he:L.isEmpty=true):L.all f=true:=by
 cases L with
 | nil=>rfl
 | cons _ _=>simp at he
theorem zG {α:Type} (f t:α) (b:B0):Z (motive:=fun _=>α) f t b=if b then t else f:=by
 cases b<;>rfl
lemma yG (a b:ℕ):U a b=a&&&b:=rfl
lemma ye (a b:ℕ):I a b=a|||b:=rfl
lemma zE (a b:ℕ):jH a b=a^^^b:=rfl
theorem zz (n:ℕ) (f:ℕ->B0):st n f=f n:=by cases n<;>rfl
theorem aK {α:Type} (n:ℕ) (f:ℕ->α):stT n f=f n:=by cases n<;>rfl
theorem vy (x y:B0):orB x y=(x||y):=by cases x<;>rfl
theorem am (ls a b s:ℕ) (h:ls=0∨ls=a∨ls=b∨ls < s):qv ls a b s=true:=by
 unfold qv; simp only [zG]
 rcases h with rfl | h | h | hlt
 · simp
 · subst h; simp [jv]
 · subst h; simp [jv]
 · have hble:jD s ls=false:=by
     cases hb:jD s ls
     · rfl
     · have:=xc.mp hb; omega
   split_ifs<;>simp_all
theorem az (ls a s:ℕ) (h:ls=0∨ls=a∨ls < s):zA ls a s=true:=by
 unfold zA; simp only [zG]
 rcases h with rfl | h | hlt
 · simp
 · subst h; simp [jv]
 · have hble:jD s ls=false:=by
     cases hb:jD s ls
     · rfl
     · have:=xc.mp hb; omega
   split_ifs<;>simp_all
theorem vn (d:B0):yj d []=0:=rfl
theorem yF (d:B0) (w:W) (ws:L0 W):yj d (w::ws)=(yO d w)|||yj d ws:=rfl
theorem zI (d:B0) (l1 l2:L0 W):yj d (l1++l2)=yj d l1|||yj d l2:=by
 induction l1 with
 | nil=>simp [vn]
 | cons x xs ih=>simp [yF,ih,xC]
theorem vG (d:B0) (ws:L0 W) (r:ℕ):
   (yj d ws).testBit r=ws.any (fun w=>(yO d w).testBit r):=by
 induction ws with
 | nil=>simp [vn]
 | cons w ws ih=>simp [yF,ih]
theorem aE (z:ℕ) (ws:L0 W):aJ z ws=decide (z∈ws.map W.tt):=by
 induction ws with
 | nil=>rfl
 | cons x xs ih=>
   change Z (motive:=fun _=>B0) (aJ z xs) true (F z x.tt)=_
   rw [zG,ih]
   by_cases h:z=x.tt
   · simp [h]
   · have hb:F z x.tt=false:=by
       cases hq:F z x.tt
       · rfl
       · exact absurd (jv.mp hq) h
     simp [h,hb]
lemma zo {xZ z:ℕ} {ws:L0 W} (h0:z≠0) (h1:z≠xZ) (hm:z∉ws.map W.tt):
   yQ xZ z ws=true:=by
 unfold yQ; simp only [zG,aE]
 have hb0:F z 0=false:=by cases h:F z 0; rfl; exact absurd (jv.mp h) h0
 have hb1:F z xZ=false:=by cases h:F z xZ; rfl; exact absurd (jv.mp h) h1
 simp [hb0,hb1,hm]
theorem qV (xs acc:L0 W) (k:L0 W->B0):ao xs acc k=k (xs.reverse++acc):=by
 induction xs generalizing acc with
 | nil=>rfl
 | cons x xs ih=>change ao xs (x::acc) k=_; rw [ih]; simp [xq]
theorem qm (xK:ℕ) (ws:L0 W):ze xK ws=decide (ws.map W.tt=[xK]):=by
 cases ws with
 | nil=>rfl
 | cons a t=>
   cases t with
   | nil=>
     change F a.tt xK=decide ([a.tt]=[xK])
     by_cases h:a.tt=xK
     · simp [h]
     · have hb:F a.tt xK=false:=by
         cases hq:F a.tt xK
         · rfl
         · exact absurd (jv.mp hq) h
       simp [h,hb]
   | cons b t2=>
     change false=decide (a.tt::b.tt::t2.map W.tt=[xK])
     simp
theorem qU (ws:L0 W):aC ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>exact congrArg jc ih
theorem qi (m60:ℕ) (vY vX:B0) (ym:ℕ->B0->ℕ->L0 W->B0)
   (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):
   vu m60 vY vX ym ls nt pz c=
     (vv m60 vY vX ls nt pz c).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold vu vv; simp only [zG]
 cases vY
 · simp only [J,↓reduceIte]
   cases vX
   · simp
   · simp only [↓reduceIte]; cases vI m60 c<;>simp
 · simp only [↓reduceIte]; cases F (yj false c) m60<;>simp
lemma vZ {α:Type} (c:B0) (l:L0 α) (f:α->B0):
   (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
theorem qT (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a b:W) (sa sb yV:ℕ) (pre mid xY:L0 W) (yd:B0):
   qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY yd=
     (yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV (qr pre mid xY) xY yd).any
       (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold qY yT qr
 simp only [zz,zG,qV,vy,qi]
 have hd:∀ (b1:B0) (c:B0),(if b1=true then c else false)=(b1&&c):=by
   intro b1 c; cases b1<;>simp
 cases yd<;>simp only [↓reduceIte,J]
 · cases qv ls a.tt b.tt (U a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (I a.a b.a) (U a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (U a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
 · cases qv ls a.tt b.tt (I a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (U a.a b.a) (I a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (I a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
theorem qX (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a:W) (sa:ℕ) (pre:L0 W):
   ∀ rem mid yV,
     qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre rem mid yV=
       (yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre rem mid yV).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons b xY ih=>
   intro mid yV
   change st (yO d b) (fun sb=>
     Z (motive:=fun _=>B0)
       (Z (motive:=fun _=>B0) (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xY (b::mid) (I yV sb)) true
         (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY true))
       true
       (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY false))=_
   rw [zz,zG,zG,ih,qT,qT]
   simp only [yZ,xv]
   cases (yT xZ m60 xQ d xN sz ls nt pz ws a b sa (yO d b) yV (qr pre mid xY) xY false).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>
   cases (yT xZ m60 xQ d xN sz ls nt pz ws a b sa (yO d b) yV (qr pre mid xY) xY true).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem qZ (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W):
   ∀ rem pre ya,
     qg xZ m60 xQ d xN sz ls nt pz ym ws rem pre ya=
       (yC xZ m60 xQ d xN sz ls nt pz ws rem pre ya).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons a xR ih=>
   intro pre ya
   change st (yO d a) (fun sa=>
     Z (motive:=fun _=>B0)
       (qg xZ m60 xQ d xN sz ls nt pz ym ws xR (a::pre) (I ya sa)) true
       (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xR [] ya))=_
   rw [zz,zG,ih,qX]
   simp only [yC,xv]
   cases (yZ xZ m60 xQ d xN sz ls nt pz ws a (yO d a) pre xR [] ya).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem aH (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a:W) (ya:ℕ) (pre xY:L0 W):
   aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY=
     (vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY).any
       (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold aG vp
 simp only [zz,zG,qV,vy,qi]
 have hd:∀ (b1:B0) (c:B0),(if b1=true then c else false)=(b1&&c):=by
   intro b1 c; cases b1<;>simp
 have ho:∀ (b1:B0) (c:B0),(if b1=true then c else true)=(!b1||c):=by
   intro b1 c; cases b1<;>simp
 cases zA ls a.tt (jH xZ a.tt)
 · simp
 · simp only [↓reduceIte,jt,J]
   cases F (U (js pz a.c) xQ) xQ
   · simp
   · simp only [↓reduceIte,jt,J]
     cases yQ xZ (jH xZ a.tt) ws
     · simp
     · simp only [↓reduceIte,jt,J,xv,vZ,hd,ho,Bool.and_assoc]
theorem aF (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W):
   ∀ rem pre ya,
     aL xS xZ m60 xQ xN sz ls pz ym ws rem pre ya=
       (zH xS xZ m60 xQ xN sz ls pz ws rem pre ya).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons a xY ih=>
   intro pre ya
   change Z (motive:=fun _=>B0)
     (aL xS xZ m60 xQ xN sz ls pz ym ws xY (a::pre) (I ya a.s1)) true
     (aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY)=_
   rw [zG,ih,aH]
   simp only [zH,xv]
   cases (vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem qM (xS:B0) (xZ xK m60 xQ:ℕ) (nk:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (st0:St):
   qL xS xZ xK m60 xQ nk ym st0.ls st0.nt st0.pz st0.ws=
     (ze xK st0.ws||(kidsL xS xZ m60 xQ nk st0).any (fun s=>ym s.ls s.nt s.pz s.ws)):=by
 unfold qL kidsL
 simp only [zz,vy,zG,qZ,aF]
 congr 1
 cases st0.nt
 · simp only [J,xi,↓reduceIte]
   cases F (yj false st0.ws) m60<;>simp
 · simp only [jt,J,↓reduceIte]
   cases F (aC st0.ws) (jc (jc nk))
   · simp [xv]
   · cases F (yj false st0.ws) m60<;>simp
theorem expand_refute (xS:B0) (xZ xK ngoal m60 xQ k:ℕ) (L:L0 St)
   (h1:L.all (fun s=>!ze xK s.ws)=true)
   (h2:(L.flatMap (kidsL xS xZ m60 xQ (k+2))).all
     (fun s=>!noptF xS xZ xK ngoal m60 xQ (k+2) s.ls s.nt s.pz s.ws)=true):
   L.all (fun s=>!noptF xS xZ xK ngoal m60 xQ (k+3) s.ls s.nt s.pz s.ws)=true:=by
 rw [xm]; intro s hs
 change !qL xS xZ xK m60 xQ (k+2) (noptF xS xZ xK ngoal m60 xQ (k+2)) s.ls s.nt s.pz s.ws=true
 rw [qM]
 have hng:ze xK s.ws=false:=by simpa using xm.mp h1 s hs
 rw [hng,Bool.false_or,xh]
 cases h:(kidsL xS xZ m60 xQ (k+2) s).any (fun c=>noptF xS xZ xK ngoal m60 xQ (k+2) c.ls c.nt c.pz c.ws)
 · rfl
 · exfalso
   obtain ⟨c,hc,hnc⟩:=jQ.mp h
   have hm:c∈L.flatMap (kidsL xS xZ m60 xQ (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=xm.mp h2 c hm
   simp [hnc] at this
end UnifiedFastEval
section Soundness
def zF (x L:ℕ) (P:ℕ->Prop):Prop:=
 x < 64^L∧∀ l < L,xO x l<=1∧(xO x l=1->P l)
structure WWF (M:ℕ) (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:W):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=zS xJ w.tt
 hhi:w.hi=zQ xJ w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:zF w.a xL.length (fun l=>w.tt&&&(xL.getD l (0,0)).1=0)
 hb:zF w.b xL.length (fun l=>w.tt&&&(xL.getD l (0,0)).1=(xL.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma yr {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w):
   zF w.c xL.length (fun l=>xU (xL.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ yN hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,vi]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=qh ha1 hb1
 refine ⟨h1,fun he=>(yf _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 · exact V (haP ha)
 · exact G (hbP hb)
lemma yP {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   w.s0.testBit r=if h:r < xJ.length then (w.tt.testBit xJ[r].1&&!w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,jy,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma vz {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   (w.hi&&&w.s1).testBit r=if h:r < xJ.length then (!w.tt.testBit xJ[r].1&&w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,jy,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma yY {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   w.s1.testBit r=if h:r < xJ.length then (w.tt.testBit xJ[r].1 !=w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma au {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b):
   let tt:=a.tt&&&b.tt
   let lo:=a.lo&&&b.lo
   let hi:=a.hi&&&b.hi
   let s1:=lo^^^hi
   let s0:=lo&&&s1
   let xa:=a.a|||b.a
   let xb:=a.b&&&b.b
   WWF M xJ xL ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [yq,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,ag]
 · rw [ha.hhi,hb.hhi,ae]
 · refine ⟨yN ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [vi]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=qh u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yq]
   rcases h2 he with h | h
   · rw [uP h,Nat.zero_and]
   · rw [vP h,Nat.and_zero]
 · refine ⟨yD ha.hb.1,fun l hl=>?_⟩
   rw [yH]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=zN u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yq,uP (h2 he).1,vP (h2 he).2,jB]
lemma aI {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b):
   let tt:=a.tt|||b.tt
   let lo:=a.lo|||b.lo
   let hi:=a.hi|||b.hi
   let s1:=lo^^^hi
   let s0:=lo&&&s1
   let xa:=a.a&&&b.a
   let xb:=a.b|||b.b
   WWF M xJ xL ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [yk,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,aD]
 · rw [ha.hhi,hb.hhi,aA]
 · refine ⟨yD ha.ha.1,fun l hl=>?_⟩
   rw [yH]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=zN u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yk,uP (h2 he).1,vP (h2 he).2]; rfl
 · refine ⟨yN ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [vi]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=qh u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yk]
   rcases h2 he with h | h
   · rw [uP h,jn,yJ (by rw [jF,jB])]
   · rw [vP h,yJ (by rw [jF,jB])]
lemma aw {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a:W}
   (hM_p:∀ pq∈xJ,M.testBit pq.1=true∧M.testBit pq.2=true)
   (hL_sub:∀ p∈xL,p.1&&&M=p.1)
   (ha:WWF M xJ xL a):
   let m60:=2^xJ.length - 1
   let lo:=m60^^^a.lo
   let hi:=m60^^^a.hi
   WWF M xJ xL ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · apply X; intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [jy,jf] at hsub ⊢
   revert hsub; cases M.testBit r<;>cases a.tt.testBit r<;>simp
 · rw [ha.hlo,ah (fun pq h=>(hM_p pq h).1)]
 · rw [ha.hhi,af (fun pq h=>(hM_p pq h).2)]
 · rw [ha.hs1]
   apply X; intro r
   simp only [jf]
   cases (2^xJ.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 · rw [ha.hs1,ha.hlo,ha.hhi]
   apply X; intro r
   simp only [jy,jf,ji,yh,yg]
   by_cases hr:r < xJ.length
   · simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit xJ[r].1<;>cases a.tt.testBit xJ[r].2<;>rfl
   · simp [hr]
 · refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   dsimp only; rw [vc (hL_sub _ hmem),hP he,xE]
 · refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   dsimp only; rw [vc (hL_sub _ hmem),hP he,Nat.xor_zero]
 · rw [ha.hc,jn]
lemma zr {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b) (yd:B0):
   ∀ l < xL.length,
     let za:=if yd then a.a&&&b.a else a.a|||b.a
     let zb:=if yd then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     xO (a.c&&&b.c) l<=xO zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases yd<;>simp only [↓reduceIte,J,yH,vi]
 · exact zO h1 h2 h3 h4
 · exact qz h1 h2 h3 h4
lemma ad (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p≠z.testBit q):
   a.testBit p≠a.testBit q∨b.testBit p≠b.testBit q:=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma ap (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
   (a z:ℕ) (hz:z∈yR M a) (hd:z.testBit p≠z.testBit q):
   a.testBit p≠a.testBit q:=by
 simp only [yR,Y,N] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd; simp only [jf,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma vH (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p=true∧z.testBit q=false):
   (a.testBit p=true∧a.testBit q=false)∨(b.testBit p=true∧b.testBit q=false):=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aj (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p=false∧z.testBit q=true):
   (a.testBit p=false∧a.testBit q=true)∨(b.testBit p=false∧b.testBit q=true):=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma yU {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {zs:L0 (B0 × ℕ)} {t:ℕ} {ws:L0 W} (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset):
   yj true ws=2^xJ.length - 1:=by
 apply X; intro r
 rw [vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jQ]
   have hpr:=hp _ (ju hr)
   have hgd:xK.testBit xJ[r].1≠xK.testBit xJ[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨w0,hw0,hd⟩:=zx (fun w=>w.testBit xJ[r].1≠w.testBit xJ[r].2)
     hgd (ad M xJ[r].1 xJ[r].2) (ap M xJ[r].1 xJ[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hw0)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [yY (hwf w hw)]; simp [hr,hd]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(yO true w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp h1
     change w.s1.testBit r=true at hwr
     rw [yY (hwf w hw)] at hwr; simp [hr] at hwr
lemma yn {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {k t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W} (hnd:(ws.map W.tt).Nodup)
   (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (hcond:t=0∨ws.length=k+1):
   yj false ws=2^xJ.length - 1:=by
 apply X; intro r
 rw [vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jQ]
   have hpr:=hp _ (ju hr)
   have hgd:xK.testBit xJ[r].1=true∧xK.testBit xJ[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   have hex:∃ w0∈(ws.map W.tt).toFinset,w0.testBit xJ[r].1=true∧w0.testBit xJ[r].2=false:=by
     rcases hcond with rfl | hc
     · exact zR (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         hgd (vH M xJ[r].1 xJ[r].2) h
     · have hcard_le:=yc h
       rw [jb hnd,jm,hc] at hcard_le
       have hzeq:zs.length=k:=by omega
       exact vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         hgd (vH M xJ[r].1 xJ[r].2) h (by rw [jb hnd,jm,hc,hzeq])
   obtain ⟨w0,hw0,hd⟩:=hex
   obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hw0)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [yP (hwf w hw)]; simp [hr,hd.1,hd.2]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(yO false w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp h1
     change w.s0.testBit r=true at hwr
     rw [yP (hwf w hw)] at hwr; simp [hr] at hwr
theorem vJ {M xK:ℕ} {xJ:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false):
   ∀ (zs:L0 (B0 × ℕ)) (t:ℕ) (s:F0 ℕ),
     xT (yl M) (yR M) xK zs t s->s.card=zs.length->
     ∃ R S:F0 ℕ,R⊆s∧S⊆s∧Disjoint R S∧
       ∀ r (hr:r < xJ.length),
         (∃ w∈R,w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)∨
         (∃ w∈S,w.testBit xJ[r].1=false∧w.testBit xJ[r].2=true):=by
 intro zs; induction zs with
 | nil=>intro t s h hc; change s={xK} at h; simp [h] at hc
 | cons p zs ih=>
   rcases p with ⟨vh,z⟩
   intro t s htr hc
   cases vh with
   | false=>
     rcases htr with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htcard:=yc htl; rw [O hzr] at htcard
     have hs':s=insert a (insert b xR):=by rw [hs]; ext x; simp
     by_cases hreuse:a∈xR∨b∈xR
     · have hrc:xR.card ≥ zs.length:=by
         rw [hs'] at hc; simp only [ja] at hc
         rcases hreuse with ha' | hb'
         · rw [Finset.insert_comm,jY ha'] at hc
           have:=jG b xR; omega
         · rw [jY hb'] at hc
           have:=jG a xR; omega
       have ht_eq:(insert z xR).card=zs.length+1:=by
         rw [O hzr]; omega
       refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
       have hpr:=hp _ (ju hr)
       obtain ⟨w,hw,hd⟩:=vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         ⟨hpr.2.1,hpr.2.2.2⟩ (vH M xJ[r].1 xJ[r].2) htl ht_eq
       rcases H.mp hw with rfl | hw'
       · rcases vH M xJ[r].1 xJ[r].2 a b w hz hd with h1 | h2
         · exact V ⟨a,hs' ▸ by simp,h1⟩
         · exact V ⟨b,hs' ▸ by simp,h2⟩
       · exact V ⟨w,hs' ▸ by simp [hw'],hd⟩
     · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:=hreuse
       have hsc:s.card=xR.card+2:=by
         rw [hs',O (by simp [hab,ha_nr]),O hb_nr]
       have ht_eq:(insert z xR).card=zs.length:=by
         rw [O hzr]; simp only [ja] at hc; omega
       obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih t (insert z xR) htl ht_eq
       have hsubR:R'.erase z⊆xR:=fun u hu=>
         (H.mp (hR' (jo.mp hu).2)).resolve_left (jo.mp hu).1
       have hsubS:S'.erase z⊆xR:=fun u hu=>
         (H.mp (hS' (jo.mp hu).2)).resolve_left (jo.mp hu).1
       by_cases hzR:z∈R'
       · have hzS:z∉S':=Finset.disjoint_left.mp hdisj hzR
         have hSrest:S'⊆xR:=fun u hu=>(H.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
         refine ⟨insert a (insert b (R'.erase z)),S',
           hs' ▸ jg a (jg b hsubR),
           hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
         · rw [Finset.disjoint_left]; intro u hu huS
           rcases H.mp hu with rfl | hu1
           · exact ha_nr (hSrest huS)
           · rcases H.mp hu1 with rfl | hu2
             · exact hb_nr (hSrest huS)
             · exact Finset.disjoint_left.mp hdisj (jo.mp hu2).2 huS
         · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
           · by_cases hwz:w=z
             · subst hwz
               rcases vH M xJ[r].1 xJ[r].2 a b w hz hw0 with h1 | h2
               · exact V ⟨a,by simp,h1⟩
               · exact V ⟨b,by simp,h2⟩
             · exact V ⟨w,by simp [hwz,hw],hw0⟩
           · exact G ⟨w,hw,hwA⟩
       · by_cases hzS:z∈S'
         · have hRrest:R'⊆xR:=fun u hu=>(H.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
           refine ⟨R',insert a (insert b (S'.erase z)),
             hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
             hs' ▸ jg a (jg b hsubS),?_,fun r hr=>?_⟩
           · rw [Finset.disjoint_right]; intro u hu huR
             rcases H.mp hu with rfl | hu1
             · exact ha_nr (hRrest huR)
             · rcases H.mp hu1 with rfl | hu2
               · exact hb_nr (hRrest huR)
               · exact Finset.disjoint_right.mp hdisj (jo.mp hu2).2 huR
           · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
             · exact V ⟨w,hw,hw0⟩
             · by_cases hwz:w=z
               · subst hwz
                 rcases aj M xJ[r].1 xJ[r].2 a b w hz hwA with h1 | h2
                 · exact G ⟨a,by simp,h1⟩
                 · exact G ⟨b,by simp,h2⟩
               · exact G ⟨w,by simp [hwz,hw],hwA⟩
         · have hRrest:R'⊆xR:=fun u hu=>(H.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
           have hSrest:S'⊆xR:=fun u hu=>(H.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
           exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
   | true=>
     rcases htr with ⟨_,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htcard:=yc htl; rw [O hzr] at htcard
     have hs':s=insert a xR:=by rw [hs]; ext x; simp
     have ha_nr:a∉xR:=by
       intro hm; rw [hs',jY hm] at hc; simp only [ja] at hc; omega
     have hsc:s.card=xR.card+1:=by rw [hs',O ha_nr]
     have ht_eq:(insert z xR).card=zs.length+1:=by
       rw [O hzr]; simp only [ja] at hc; omega
     have hzeq:z=M^^^a:=N.mp (Y.mp hz).1
     refine ⟨xR,{a},fun u hu=>hs' ▸ by simp [hu],xy.mpr (hs' ▸ by simp),
       Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
     have hpr:=hp _ (ju hr)
     obtain ⟨w,hw,hd⟩:=vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (vH M xJ[r].1 xJ[r].2) htl ht_eq
     rcases H.mp hw with rfl | hw'
     · right; refine ⟨a,jO _,?_⟩
       rw [hzeq,jf,jf,hpr.1,hpr.2.2.1] at hd
       cases ha1:a.testBit xJ[r].1<;>cases ha2:a.testBit xJ[r].2<;>simp_all
     · exact V ⟨w,hw',hd⟩
lemma vR {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (xR:L0 W) (hwf:∀ w∈xR,WWF M xJ xL w)
   (R S:F0 ℕ) (r0 sA:ℕ)
   (hR:R⊆(xR.map W.tt).toFinset) (hS:S⊆(xR.map W.tt).toFinset)
   (hcov:∀ r (hr:r < xJ.length),r0.testBit r=true∨sA.testBit r=true∨
     (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
     (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true))
   (hhi:∀ r,xJ.length<=r->r0.testBit r=false∧sA.testBit r=false):
   F (I (I r0 sA) (yj true xR)) (2^xJ.length - 1)=true:=by
 rw [jv,ye,ye]
 apply X; intro r
 rw [jz,jz,vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jE]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   · exact V (V h1)
   · exact V (G h2)
   · right; rw [jQ]
     obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [yY (hwf w hw)]; simp [hr,hu1,hu2]
   · right; rw [jQ]
     obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [yY (hwf w hw)]; simp [hr,hu1,hu2]
 · simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (xx hr)
   have h3:xR.any (fun w=>(yO true w).testBit r)=false:=by
     cases hq:xR.any (fun w=>(yO true w).testBit r)
     · rfl
     · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp hq
       change w.s1.testBit r=true at hwr
       rw [yY (hwf w hw)] at hwr; simp [hr] at hwr
   simp [h1,h2,h3]
lemma zg {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}:
   ∀ (ws:L0 W),(ws.map W.tt).Nodup->(∀ w∈ws,WWF M xJ xL w)->
   ∀ (R S:F0 ℕ) (r0 sA:ℕ),
     R⊆(ws.map W.tt).toFinset->S⊆(ws.map W.tt).toFinset->Disjoint R S->
     (∀ r (hr:r < xJ.length),r0.testBit r=true∨sA.testBit r=true∨
       (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
       (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true))->
     (∀ r,xJ.length<=r->r0.testBit r=false∧sA.testBit r=false)->
     vd (2^xJ.length - 1) ws r0 sA=true:=by
 intro ws; induction ws with
 | nil=>
   intro _ _ R S r0 sA hR hS _ hcov hhi
   have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
   have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
   subst hR0 hS0
   change F (I r0 sA) (2^xJ.length - 1)=true
   rw [jv,ye]; apply X; intro r
   rw [jz,ji]
   by_cases hr:r < xJ.length
   · simp only [hr,decide_true,jE]
     rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
     · exact V h1
     · exact G h2
     · simp at hw
     · simp at hw
   · simp only [hr,decide_false]
     have ⟨h1,h2⟩:=hhi r (xx hr); simp [h1,h2]
 | cons w xR ih=>
   intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
   have hnd':w.tt∉xR.map W.tt∧(xR.map W.tt).Nodup:=jd.mp hnd
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   change (stT (U w.hi w.s1) (fun wA=>stT (yj true xR) (fun suf=>
     fun r0 sA=>Z (st (I r0 w.s0) (fun r1=>st (I sA wA) (fun s1=>
       Z (Z (orB
         (Z false (vd (2^xJ.length - 1) xR r1 sA) (F (I (I r1 sA) suf) (2^xJ.length - 1)))
         (Z false (vd (2^xJ.length - 1) xR r0 s1) (F (I (I r0 s1) suf) (2^xJ.length - 1))))
         (Z false (vd (2^xJ.length - 1) xR r1 sA) (F (I (I r1 sA) suf) (2^xJ.length - 1)))
         (F s1 sA))
         (Z false (vd (2^xJ.length - 1) xR r0 s1) (F (I (I r0 s1) suf) (2^xJ.length - 1)))
         (F r1 r0))))
       true (F (I r0 sA) (2^xJ.length - 1))))) r0 sA=true
   simp only [aK,zz,zG]
   by_cases hdone:F (I r0 sA) (2^xJ.length - 1)=true
   · simp only [hdone,↓reduceIte]
   · simp only [hdone,J,↓reduceIte]
     have hsub_er:∀ (A:F0 ℕ),A⊆((w::xR).map W.tt).toFinset->A.erase w.tt⊆(xR.map W.tt).toFinset:=by
       intro A hA u hu
       have hu':=jo.mp hu
       have hm:=jq.mp (hA hu'.2)
       exact jq.mpr ((je.mp hm).resolve_left hu'.1)
     have hhi_r1:∀ r,xJ.length<=r->(I r0 w.s0).testBit r=false∧sA.testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < xJ.length:=by omega
       rw [ye,jz,yP hwf_w]; simp [h1,h2,hlt]
     have hhi_s1:∀ r,xJ.length<=r->r0.testBit r=false∧(I sA (U w.hi w.s1)).testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < xJ.length:=by omega
       rw [ye,jz,yG,vz hwf_w]; simp [h1,h2,hlt]
     have hcov_R:w.tt∉S->∀ r (hr:r < xJ.length),(I r0 w.s0).testBit r=true∨sA.testBit r=true∨
         (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
         (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
       intro hwS r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; rw [ye,jz,h1]; rfl
       · right; left; exact h2
       · by_cases huw:u=w.tt
         · subst huw; left; rw [ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
         · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
       · right; right; right; exact ⟨u,hu,hu1,hu2⟩
     have hcov_S:w.tt∉R->∀ r (hr:r < xJ.length),r0.testBit r=true∨(I sA (U w.hi w.s1)).testBit r=true∨
         (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
         (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
       intro hwR r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; exact h1
       · right; left; rw [ye,jz,h2]; rfl
       · right; right; left; exact ⟨u,hu,hu1,hu2⟩
       · by_cases huw:u=w.tt
         · subst huw; right; left; rw [ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
         · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
     by_cases hr1:F (I r0 w.s0) r0=true
     · simp only [hr1,↓reduceIte]
       have heq_r:I r0 w.s0=r0:=jv.mp hr1
       have hcov':∀ r (hr:r < xJ.length),r0.testBit r=true∨(I sA (U w.hi w.s1)).testBit r=true∨
           (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
           (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         · left; exact h1
         · right; left; rw [ye,jz,h2]; rfl
         · by_cases huw:u=w.tt
           · subst huw; left; rw [← heq_r,ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
           · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
         · by_cases huw:u=w.tt
           · subst huw; right; left; rw [ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
           · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
       have hsuf:=vR xR hwf_r (R.erase w.tt) (S.erase w.tt) r0 (I sA (U w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
       simp only [hsuf,↓reduceIte]
       exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (I sA (U w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (jZ _ _) (jZ _ _)) hcov' hhi_s1
     · simp only [hr1,J,↓reduceIte]
       by_cases hs1:F (I sA (U w.hi w.s1)) sA=true
       · simp only [hs1,↓reduceIte]
         have heq_s:I sA (U w.hi w.s1)=sA:=jv.mp hs1
         have hcov':∀ r (hr:r < xJ.length),(I r0 w.s0).testBit r=true∨sA.testBit r=true∨
             (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
             (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
           intro r hr
           rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
           · left; rw [ye,jz,h1]; rfl
           · right; left; exact h2
           · by_cases huw:u=w.tt
             · subst huw; left; rw [ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
             · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
           · by_cases huw:u=w.tt
             · subst huw; right; left; rw [← heq_s,ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
             · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
         have hsuf:=vR xR hwf_r (R.erase w.tt) (S.erase w.tt) (I r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
         simp only [hsuf,↓reduceIte]
         exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (I r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) (hdisj.mono (jZ _ _) (jZ _ _)) hcov' hhi_r1
       · simp only [hs1,J,↓reduceIte,vy,jE]
         by_cases hwS:w.tt∈S
         · right
           have hwR:w.tt∉R:=Finset.disjoint_right.mp hdisj hwS
           have hRrest:R⊆(xR.map W.tt).toFinset:=fun u hu=>
             jq.mpr ((je.mp (jq.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
           have hsuf:=vR xR hwf_r R (S.erase w.tt) r0 (I sA (U w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
           simp only [hsuf,↓reduceIte]
           exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (I sA (U w.hi w.s1))
             hRrest (hsub_er S hS) (hdisj.mono_right (jZ _ _)) (hcov_S hwR) hhi_s1
         · left
           have hSrest:S⊆(xR.map W.tt).toFinset:=fun u hu=>
             jq.mpr ((je.mp (jq.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
           have hsuf:=vR xR hwf_r (R.erase w.tt) S (I r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
           simp only [hsuf,↓reduceIte]
           exact ih hnd'.2 hwf_r (R.erase w.tt) S (I r0 w.s0) sA
             (hsub_er R hR) hSrest (hdisj.mono_left (jZ _ _)) (hcov_R hwS) hhi_r1
lemma vq {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {k t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W} (hnd:(ws.map W.tt).Nodup)
   (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (hc:ws.length=k):
   vI (2^xJ.length - 1) ws=true:=by
 unfold vI; rw [zG]
 by_cases h0:F (yj false ws) (2^xJ.length - 1)=true
 · simp only [h0,↓reduceIte]
 · simp only [h0,J,↓reduceIte]
   have hcard_le:=yc h
   rw [jb hnd,jm,hc] at hcard_le
   by_cases htight:zs.length+1=k
   · exfalso
     have hcut0:=yn hp hnd hwf h (Nat.le_refl _) (G (by omega))
     simp [hcut0] at h0
   · have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
       vJ hp zs t (ws.map W.tt).toFinset h (by rw [jb hnd,jm,hc,hzeq])
     exact zg ws hnd hwf R S 0 0 hR hS hdisj
       (fun r hr=>G (G (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma yS {ws:L0 W} {x:ℕ} (hnd:(ws.map W.tt).Nodup)
   (h:(ws.map W.tt).toFinset={x}):∃ a,ws=[a]∧a.tt=x:=by
 have hlen:ws.length=1:=by rw [← jm W.tt,← jb hnd,h,jk]
 match ws,hlen,h with
 | [a],_,h=>
   have ha:a.tt∈({x}:F0 ℕ):=h ▸ by simp
   exact ⟨a,rfl,N.mp ha⟩
lemma zZ {α:Type} {ws:L0 α} {a b:α} (ha:a∈ws) (hb:b∈ws) (hab:a≠b):
   ∃ l0 l1 xY,
     ws=l0++(a::(l1++(b::xY)))∨ws=l0++(b::(l1++(a::xY))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih=>
   rcases je.mp ha with rfl | ha'
   · have hb':b∈xs:=(je.mp hb).resolve_left (Ne.symm hab)
     obtain ⟨l1,xY,hxs⟩:=List.append_of_mem hb'
     exact ⟨[],l1,xY,V (by simp [hxs])⟩
   · rcases je.mp hb with rfl | hb'
     · obtain ⟨l1,xY,hxs⟩:=List.append_of_mem ha'
       exact ⟨[],l1,xY,G (by simp [hxs])⟩
     · obtain ⟨l0,l1,xY,h | h⟩:=ih ha' hb'
       · exact ⟨x::l0,l1,xY,V (by simp [h])⟩
       · exact ⟨x::l0,l1,xY,G (by simp [h])⟩
lemma vL {M xK:ℕ} {nt:B0} {t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hnt:nt=false->t=0)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset) (hle:zs.length<=1):
   vb nt xK (M^^^xK) ws=true:=by
 cases zs with
 | nil=>
   obtain ⟨a,rfl,ha⟩:=yS hnd h
   simp [vb,vy,ha]
 | cons p zs=>
   rcases p with ⟨vh,z⟩
   have hz0:zs=[]:=jX (by simp only [ja] at hle; omega)
   subst hz0
   cases vh with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     change insert z xR={xK} at htl
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hr0:xR=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=xK:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map W.tt).toFinset={a,b}:=by simpa using hs
     have hlen:ws.length=2:=by
       rw [← jm W.tt,← jb hnd,hs',Finset.card_pair hab]
     match ws,hlen,hs' with
     | [x,y],_,hs'=>
       have hxy_fs:({x.tt,y.tt}:F0 ℕ)={a,b}:=by simpa using hs'
       have hxy:(x.tt=a∧y.tt=b)∨(x.tt=b∧y.tt=a):=by
         have hx:x.tt∈({a,b}:F0 ℕ):=hxy_fs ▸ by simp
         have hy:y.tt∈({a,b}:F0 ℕ):=hxy_fs ▸ by simp
         simp only [H,N] at hx hy
         have hne:x.tt≠y.tt:=by simpa using (jd.mp hnd).1
         rcases hx with h1 | h1<;>rcases hy with h2 | h2<;>
           first | exact absurd (h1.trans h2.symm) hne | exact V ⟨h1,h2⟩ | exact G ⟨h1,h2⟩
       simp only [yl,Y,H,N] at hz
       rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rcases hz.1 with he | he<;>simp [vb,vy,h1,h2,← he]
       · rcases hz.1 with he | he
         · simp only [vb,vy,jE,jv,yG]; left; rw [h1,h2,jr,← he]
         · simp only [vb,vy,jE,jv,ye]; right; rw [h1,h2,jn,← he]
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hnt_t:nt=true:=by cases nt; exact absurd (hnt rfl) (by omega); rfl
     subst hnt_t
     change insert z xR={xK} at htl
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hr0:xR=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=xK:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map W.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=yS hnd hs'
     simp only [yR,Y,N] at hz
     have hae:a=M^^^z:=by
       have:=congrArg (M^^^·) hz.1; simpa [← xo] using this.symm
     simp [vb,vy,hx,hae]
lemma zW {M xK:ℕ} {nt:B0} {t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hsub:∀ w∈ws,w.tt&&&M=w.tt) (ht0:xK≠0) (ht1:xK≠M)
   (hnt:nt=false->t=0)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset) (hle:zs.length<=2):
   vm nt M xK (M^^^xK) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0∧(M^^^a)|||a=M:=by
   intro a ha; constructor
   · apply X; intro r
     have hr:=congrArg (fun n=>n.testBit r) ha
     simp only [jy,jf,Nat.zero_testBit] at hr ⊢
     revert hr; cases M.testBit r<;>cases a.testBit r<;>simp
   · apply X; intro r
     have hr:=congrArg (fun n=>n.testBit r) ha
     simp only [jy,jz,jf] at hr ⊢
     revert hr; cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 · have hr1:=vL hnd hnt h h1
   cases ws with
   | nil=>simp [vb] at hr1
   | cons a t=>
     cases t with
     | nil=>simpa [vm,vb] using hr1
     | cons b t2=>
       cases t2 with
       | nil=>
         simp only [vb,vy,jE,jv] at hr1
         simp only [vm,zz,vy,jE,jv]
         rcases hr1 with h | h
         · right; right; left; exact h
         · right; right; right; left; exact h
       | cons _ _=>simp [vb] at hr1
 · have hlen2:zs.length=2:=by omega
   have hcard_ws:=yc h
   rw [jb hnd,jm,hlen2] at hcard_ws
   match zs,hlen2 with
   | [(u1,z1),(u2,z2)],_=>
     have hdecomp:(u1=true->1<=t)∧(u2=true->1<=t - u1.toNat)∧
         ∃ s1 s2,yB (yl M) (yR M) (ws.map W.tt).toFinset u1 z1 s1∧
           yB (yl M) (yR M) s1 u2 z2 s2∧s2={xK}:=by
       cases u1<;>cases u2
       · rcases h with ⟨s1,hs1,s2,hs2,htl⟩; exact ⟨(fun h=>by
       cases h),(fun h=>by cases h),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨s1,hs1,ht2,s2,hs2,htl⟩; exact ⟨(fun h=>by
       cases h),(fun _=>ht2),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨ht1,s1,hs1,s2,hs2,htl⟩; exact ⟨(fun _=>ht1),(fun h=>by
       cases h),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨ht1,s1,hs1,ht2,s2,hs2,htl⟩; exact ⟨(fun _=>ht1),(fun _=>ht2),s1,s2,hs1,hs2,htl⟩
     obtain ⟨hu1_t,hu2_t,s1,s2,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hdecomp
     have hzr2:z2∉rest2:=fun hm=>hout2 (hs1 ▸ jj _ hm)
     have hr20:rest2=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr2,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr20
     have hz2g:z2=xK:=Finset.singleton_injective (by simpa using htl)
     subst z2
     have hs1':insert z1 rest1=A2:=by simpa using hs1
     have hzr1:z1∉rest1:=fun hm=>hout1 (hs0 ▸ jj _ hm)
     have hws_ne:ws≠[]:=by
       intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
       cases u1
       · rcases hok1 with ⟨a,_,_,rfl,_⟩
         exact absurd (hs0 ▸ jx _ (by simp):a∈(∅:F0 ℕ)) (Finset.notMem_empty a)
       · rcases hok1 with ⟨a,rfl,_⟩
         exact absurd (hs0 ▸ jx _ (by simp):a∈(∅:F0 ℕ)) (Finset.notMem_empty a)
     match ws,hcard_ws,hws_ne with
     | [x],_,_=>
       have hxfs:({x.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       cases u1
       · exfalso
         rcases hok1 with ⟨a,b,hab,rfl,_⟩
         have ha:a∈({x.tt}:F0 ℕ):=hxfs ▸ jx _ (by simp)
         have hb:b∈({x.tt}:F0 ℕ):=hxfs ▸ jx _ (by simp)
         simp only [N] at ha hb; exact hab (ha.trans hb.symm)
       · rcases hok1 with ⟨a,rfl,hz1⟩
         have hxa:x.tt=a:=(N.mp (hxfs ▸ jx _ (by simp))).symm
         have hz1_eq:z1=M^^^a:=N.mp (Y.mp hz1).1
         have hr1_sub:rest1⊆{a}:=by
           intro u hu; have:u∈({x.tt}:F0 ℕ):=hxfs ▸ jj _ hu
           simpa [hxa] using this
         cases u2
         · exfalso
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hsub2:({u,v}:F0 ℕ)⊆{z1,a}:=hs1' ▸ jg z1 hr1_sub
           have hu:u=z1∨u=a:=by simpa using hsub2 (by simp)
           have hv:v=z1∨v=a:=by simpa using hsub2 (by simp)
           have huv_pair:(u=z1∧v=a)∨(u=a∧v=z1):=by
             rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>
               first | exact absurd rfl huv | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
           have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
           simp only [yl,Y,H,N] at hz2
           rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (jr _ _ ▸ hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (jn _ _ ▸ hz1_eq ▸ hza.2))
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:xK=M^^^z1:=by
             have:=N.mp (Y.mp hz2).1
             rwa [← hu_eq] at this
           have hxt:x.tt=xK:=by rw [hz2_eq,hz1_eq,← xo,xE,Nat.zero_xor,hxa]
           simp [vm,vy,hxt]
     | [x,y],_,_=>
       have hndxy:x.tt≠y.tt:=by simpa using (jd.mp hnd).1
       have hxyfs:({x.tt,y.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       have hmem_xy:∀ u,u∈A1 ∪ rest1->u=x.tt∨u=y.tt:=fun u hu=>by
         rw [← hxyfs] at hu; simpa only [H,N] using hu
       cases u1
       · rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         have hab_xy:(a=x.tt∧b=y.tt)∨(a=y.tt∧b=x.tt):=by
           have ha:=hmem_xy a (jx _ (by simp))
           have hb:=hmem_xy b (jx _ (by simp))
           rcases ha with rfl | rfl<;>rcases hb with rfl | rfl<;>
             first | exact absurd rfl hab | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
         have hz1_op:z1=x.tt&&&y.tt∨z1=x.tt|||y.tt:=by
           simp only [yl,Y,H,N] at hz1
           rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · exact hz1.1
           · rcases hz1.1 with h | h
             · left; rw [h,jr]
             · right; rw [h,jn]
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           simp only [vm,zz,vy,jE,jv,yG,ye]
           have hz1_uv:z1=u∨z1=v:=by
             have:z1∈({u,v}:F0 ℕ):=hs1' ▸ jl _ _
             simpa using this
           have hother:∃ w,(w=x.tt∨w=y.tt)∧((u=z1∧v=w)∨(u=w∧v=z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v∈rest1:=(H.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:F0 ℕ)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (jj _ hv),V ⟨rfl,rfl⟩⟩
             · have hu:u∈rest1:=(H.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:F0 ℕ)))).resolve_left huv
               exact ⟨u,hmem_xy u (jj _ hu),G ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [yl,Y,H,N] at hz2
           have htz:xK=z1&&&w∨xK=z1|||w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q∧(p&&&q)|||p=p∧
               (p|||q)&&&p=p∧(p|||q)|||p=p|||q:=fun p q=>by
             refine ⟨?_,?_,?_,?_⟩<;>(apply X; intro r; simp only [jy,jz]; cases p.testBit r<;>cases q.testBit r<;>rfl)
           rcases hz1_op with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases htz with h | h
           · right; right; left; rw [h,(habsorb x.tt y.tt).1]
           · left; rw [h,(habsorb x.tt y.tt).2.1]
           · right; right; left; rw [h,jr x.tt y.tt,(habsorb y.tt x.tt).1,jr]
           · right; left; rw [h,jr x.tt y.tt,(habsorb y.tt x.tt).2.1]
           · left; rw [h,(habsorb x.tt y.tt).2.2.1]
           · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
           · right; left; rw [h,jn x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
           · right; right; right; left; rw [h,jn x.tt y.tt,(habsorb y.tt x.tt).2.2.2,jn]
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hnt_t:nt=true:=by
             cases nt
             · have:=hu2_t rfl; have:=hnt rfl; simp at*; omega
             · rfl
           subst hnt_t
           simp only [vm,zz,vy,jE,jv,yG,ye,zE]
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:z1=M^^^xK:=by
             have h1:=N.mp (Y.mp hz2).1
             rw [← hu_eq] at h1
             have:=congrArg (M^^^·) h1; simpa [← xo] using this.symm
           rcases hz1_op with he | he
           · right; right; right; right; left; exact he.symm.trans hz2_eq
           · right; right; right; right; right; left; exact he.symm.trans hz2_eq
       · rcases hok1 with ⟨a,rfl,hz1⟩
         have hnt_t:nt=true:=by
           cases nt
           · have:=hu1_t rfl; have:=hnt rfl; omega
           · rfl
         subst hnt_t
         simp only [vm,zz,vy,jE,jv,yG,ye,zE]
         have ha_xy:a=x.tt∨a=y.tt:=hmem_xy a (jx _ (by simp))
         have hz1_eq:z1=M^^^a:=N.mp (Y.mp hz1).1
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hz1_uv:z1=u∨z1=v:=by
             have:z1∈({u,v}:F0 ℕ):=hs1' ▸ jl _ _
             simpa using this
           have hother:∃ w,(w=x.tt∨w=y.tt)∧((u=z1∧v=w)∨(u=w∧v=z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v∈rest1:=(H.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:F0 ℕ)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (jj _ hv),V ⟨rfl,rfl⟩⟩
             · have hu:u∈rest1:=(H.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:F0 ℕ)))).resolve_left huv
               exact ⟨u,hmem_xy u (jj _ hu),G ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [yl,Y,H,N] at hz2
           have htz:xK=z1&&&w∨xK=z1|||w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           rcases ha_xy with rfl | rfl<;>rcases hw with rfl | rfl
           · exfalso
             have hza:=hcomp_and_or x.tt (hsub x (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases htz with h | h
             · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
           · rcases htz with h | h
             · right; right; right; right; right; right; right; right; left; rw [jr]; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; right; right; rw [jn]; exact (hz1_eq ▸ h).symm
           · exfalso
             have hza:=hcomp_and_or y.tt (hsub y (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:xK=M^^^z1:=by
             have h1:=N.mp (Y.mp hz2).1
             rwa [← hu_eq] at h1
           have hat:a=xK:=by rw [hz2_eq,hz1_eq,← xo,xE,Nat.zero_xor]
           rcases ha_xy with rfl | rfl
           · left; exact hat
           · right; left; exact hat
     | [x,y,w],_,_=>
       have hnd3:x.tt≠y.tt∧x.tt≠w.tt∧y.tt≠w.tt:=by
         have h1:=jd.mp hnd
         have h2:=jd.mp h1.2
         exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
       have h3fs:({x.tt,y.tt,w.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       have hcard3:(A1 ∪ rest1).card=3:=by
         rw [← h3fs,O (by simp [hnd3.1,hnd3.2.1]),
             O (by simp [hnd3.2.2]),jk]
       cases u1
       · rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hrcard:rest1.card=1:=by
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
             rw [O hzr1] at hc2; omega
           obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
           subst hc_eq
           have huv_pair:(u=z1∧v=c)∨(u=c∧v=z1):=by
             have h1:u∈({z1,c}:F0 ℕ):=hs1' ▸ by simp
             have h2:v∈({z1,c}:F0 ℕ):=hs1' ▸ by simp
             simp only [H,N] at h1 h2
             rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl<;>
               first | exact absurd rfl huv | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
           have habc:({a,b,c}:F0 ℕ)={x.tt,y.tt,w.tt}:=by
             rw [h3fs]; ext q; simp only [xj,H,N,or_assoc]
           have ha_nc:a≠c:=by
             intro he; subst he
             have:({a,b}:F0 ℕ) ∪ {a}={a,b}:=by ext q; simp
             rw [this] at hcard3; have:=jG a {b}; simp at this; omega
           have hb_nc:b≠c:=by
             intro he; subst he
             have:({a,b}:F0 ℕ) ∪ {b}={a,b}:=by ext q; simp
             rw [this] at hcard3; have:=jG a {b}; simp at this; omega
           have hperm3:(c=w.tt∧((a=x.tt∧b=y.tt)∨(a=y.tt∧b=x.tt)))∨
                         (c=y.tt∧((a=x.tt∧b=w.tt)∨(a=w.tt∧b=x.tt)))∨
                         (c=x.tt∧((a=y.tt∧b=w.tt)∨(a=w.tt∧b=y.tt))):=by
             have ha:a∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             have hb:b∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             have hc':c∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             simp only [H,N] at ha hb hc'
             rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl<;>
               first
               | exact absurd rfl hab
               | exact absurd rfl ha_nc
               | exact absurd rfl hb_nc
               | exact V ⟨rfl,V ⟨rfl,rfl⟩⟩
               | exact V ⟨rfl,G ⟨rfl,rfl⟩⟩
               | exact G (V ⟨rfl,V ⟨rfl,rfl⟩⟩)
               | exact G (V ⟨rfl,G ⟨rfl,rfl⟩⟩)
               | exact G (G ⟨rfl,V ⟨rfl,rfl⟩⟩)
               | exact G (G ⟨rfl,G ⟨rfl,rfl⟩⟩)
           simp only [yl,Y,H,N] at hz1 hz2
           have htz:xK=z1&&&c∨xK=z1|||c:=by
             rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           simp only [vm,zz,vy,jE,jv,yG,ye]
           have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r∧(p|||q)|||r=(q|||p)|||r∧
               (p&&&r)&&&q=(p&&&q)&&&r∧(q&&&r)&&&p=(p&&&q)&&&r∧
               (p|||r)|||q=(p|||q)|||r∧(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
             refine ⟨?_,?_,?_,?_,?_,?_⟩<;>
               (apply X; intro k; simp only [jy,jz];
                cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
           rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩<;>
             rcases hz1.1 with rfl | rfl<;>rcases htz with h | h
           all_goals
             try (rw [jr y.tt x.tt] at h)
             try (rw [jn y.tt x.tt] at h)
             try (rw [jr w.tt x.tt] at h)
             try (rw [jn w.tt x.tt] at h)
             try (rw [jr w.tt y.tt] at h)
             try (rw [jn w.tt y.tt] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
             simp [← h]
         · exfalso
           rcases hok2 with ⟨u,rfl,_⟩
           have hc1:(insert z1 rest1).card=1:=by rw [hs1',jk]
           rw [O hzr1] at hc1
           have hr0:rest1.card=0:=by omega
           have hu:=jC ({a,b}:F0 ℕ) rest1
           have h2:=jG a {b}; simp at h2; omega
       · exfalso
         rcases hok1 with ⟨a,rfl,_⟩
         have hrcard:rest1.card<=1:=by
           cases u2
           · rcases hok2 with ⟨u,v,huv,rfl,_⟩
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
             rw [O hzr1] at hc2; omega
           · rcases hok2 with ⟨u,rfl,_⟩
             have hc1:(insert z1 rest1).card=1:=by rw [hs1',jk]
             rw [O hzr1] at hc1; omega
         have hu:=jC ({a}:F0 ℕ) rest1; rw [jk] at hu; omega
     | _::_::_::_::_,hc,_=>simp only [ja] at hc; omega
end Soundness
section LaneSoundness
def xV (ws:L0 W) (l:ℕ):ℕ:=(ws.map fun w=>xO w.c l).sum
lemma zC {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {ws:L0 W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   {l:ℕ} (hl:l < xL.length):
   xV ws l<=((ws.map W.tt).toFinset.filter (fun t=>xU (xL.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [xV]
 | cons w xR ih=>
   have hnd':=jd.mp hnd
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   have iht:=ih hnd'.2 hwf_r
   have ⟨hc1,hcP⟩:=(yr hwf_w).2 l hl
   simp only [xV,jw,jW,jT,xl]
   have hnm:w.tt∉(xR.map W.tt).toFinset.filter (fun t=>xU (xL.getD l (0,0)).1 t=true):=
     fun hm=>hnd'.1 (jq.mp (Y.mp hm).1)
   by_cases hf:xU (xL.getD l (0,0)).1 w.tt=true
   · simp only [hf,↓reduceIte,O hnm]; unfold xV at iht; omega
   · have hc0:xO w.c l=0:=by
       by_contra hne; exact hf (hcP (by omega))
     simp only [hf,hc0,Nat.zero_add]; exact iht
lemma zp {l1 l2:L0 W} (hp:l1.Perm l2) (l:ℕ):xV l1 l=xV l2 l:=
 (hp.map _).sum_eq
def vS (xS nt:B0) (k:ℕ):ℕ:=
 if nt then (if xS then k else 1) else 0
def vM (xS nt:B0) (u:ℕ):ℕ:=
 if xS then u else (if nt then 0 else 1)
def qn (xS:B0) (lb:ℕ):ℕ:=
 if xS then lb - 1 else 1
def yX (xS:B0) (yM:ℕ->F0 ℕ) (xL:L0 (ℕ × ℕ))
   (k:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W):Prop:=
 pz < 64^xL.length∧
 ∀ l < xL.length,
   let M_l:=(xL.getD l (0,0)).1
   let lb_l:=(xL.getD l (0,0)).2
   xO pz l<=62∧
   ∃ u tu:ℕ,∃ av:F0 ℕ,
     tu<=vM xS nt u∧
     yb (yl M_l) (yR M_l) u tu (yM M_l) av∧
     (∀ w∈ws,inAvailM M_l av (w.tt&&&M_l))∧
     xO pz l+lb_l+xV ws l=32+u+k
lemma va {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1))
   {k t pz:ℕ} {nt:B0} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   (yw:yX xS yM xL k nt pz ws)
   (htr:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (vo:t<=vS xS nt k):
   pz&&&xW xL.length=xW xL.length:=by
 rw [yA xL.length pz yw.1]
 intro l hl
 have hmem:xL.getD l (0,0)∈xL:=by
   rw [jh,jJ hl]; exact ju hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
 have hav_fs:∀ x∈(ws.map W.tt).toFinset,inAvailM (xL.getD l (0,0)).1 av (x&&&(xL.getD l (0,0)).1):=by
   intro x hx; obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hx); exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=vO hsub_l ht0_l ht1_l zs t (ws.map W.tt).toFinset av htr hav_fs
 have hb_trim:=qu hb_m
 have hb_all:=vV hr_av hb_trim
 have hge_lb:(xL.getD l (0,0)).2<=u+m:=by
   by_contra hlt
   have hk_le:u+m<=(xL.getD l (0,0)).2 - 1:=by omega
   have ht_bnd:tu+min t m<=qn xS (xL.getD l (0,0)).2:=by
     cases xS<;>cases nt<;>simp only [vM,vS,qn,↓reduceIte,J] at htu vo ⊢<;>omega
   exact hno (buildT_mono_t (buildT_mono_k hb_all hk_le) ht_bnd)
 have hfc:=zC hnd hwf hl
 omega
lemma zu {xZ m60 xQ:ℕ} {d:B0} {xN sz ls:ℕ} {nt:B0} {pz:ℕ} {ws pre:L0 W} {a b:W}:
   ∀ (l1 acc:L0 W) (accCut:ℕ) (xY:L0 W) (c:St),
     (c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I accCut (yj d l1)) (qr pre (l1.reverse++acc) xY) xY false∨
      c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I accCut (yj d l1)) (qr pre (l1.reverse++acc) xY) xY true)->
     c∈yZ xZ m60 xQ d xN sz ls nt pz ws a (yO d a) pre (l1++(b::xY)) acc accCut:=by
 intro l1; induction l1 with
 | nil=>
   intro acc accCut xY c hc
   simp only [xB,yZ,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   rcases hc with h | h
   · exact V (V h)
   · exact V (G h)
 | cons y ys ih=>
   intro acc accCut xY c hc
   simp only [List.cons_append,yZ,jU]; right
   apply ih (y::acc) (I accCut (yO d y)) xY c
   simpa [List.reverse_cons,xq,yF,ye,xC] using hc
lemma zw {xZ m60 xQ:ℕ} {d:B0} {xN sz ls:ℕ} {nt:B0} {pz:ℕ} {ws:L0 W} {a b:W}:
   ∀ (l0 acc:L0 W) (accCut:ℕ) (l1 xY:L0 W) (c:St),
     (c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I (I accCut (yj d l0)) (yj d l1)) (qr (l0.reverse++acc) l1.reverse xY) xY false∨
      c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I (I accCut (yj d l0)) (yj d l1)) (qr (l0.reverse++acc) l1.reverse xY) xY true)->
     c∈yC xZ m60 xQ d xN sz ls nt pz ws (l0++(a::(l1++(b::xY)))) acc accCut:=by
 intro l0; induction l0 with
 | nil=>
   intro acc accCut l1 xY c hc
   simp only [xB,yC,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   left; exact zu l1 [] accCut xY c (by simpa using hc)
 | cons y ys ih=>
   intro acc accCut l1 xY c hc
   simp only [List.cons_append,yC,jU]; right
   apply ih (y::acc) (I accCut (yO d y)) l1 xY c
   simpa [List.reverse_cons,xq,yF,ye,xC] using hc
lemma qw {xS:B0} {xZ m60 xQ:ℕ} {xN sz ls pz:ℕ} {ws:L0 W} {a:W}:
   ∀ (l0 acc:L0 W) (accCut:ℕ) (xY:L0 W) (c:St),
     c∈vp xS xZ m60 xQ xN sz ls pz ws a (I accCut (yj true l0)) ((l0.reverse++acc).reverse++xY) xY->
     c∈zH xS xZ m60 xQ xN sz ls pz ws (l0++(a::xY)) acc accCut:=by
 intro l0; induction l0 with
 | nil=>
   intro acc accCut xY c hc
   simp only [xB,zH,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   left; exact hc
 | cons y ys ih=>
   intro acc accCut xY c hc
   simp only [List.cons_append,zH,jU]; right
   apply ih (y::acc) (I accCut y.s1) xY c
   simpa [List.reverse_cons,xq,yF,yO,ye,xC] using hc
lemma zj {xS:B0} {M:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {k:ℕ} {nt:B0} {pz:ℕ} {ws r:L0 W} {a b nw:W} (yd:B0)
   (hwf_a:WWF M xJ xL a) (hwf_b:WWF M xJ xL b)
   (hnw_tt:nw.tt=if yd then a.tt|||b.tt else a.tt&&&b.tt)
   (hnw_c:nw.c=(if yd then a.a&&&b.a else a.a|||b.a)|||(if yd then a.b|||b.b else a.b&&&b.b))
   (hz_bop:nw.tt∈yl M a.tt b.tt)
   (hperm:ws.Perm (a::b::r))
   (yw:yX xS yM xL (k+1) nt pz ws)
   (hge32:∀ l < xL.length,32<=xO pz l)
   (keepA keepB:B0):
   let pz0:=(pz+(a.c&&&b.c)) - nw.c
   let pz':=match keepA,keepB with
     | false,false=>pz0
     | true,false=>pz0 - a.c
     | false,true=>pz0 - b.c
     | true,true=>(pz0 - a.c) - b.c
   let cws:=match keepA,keepB with
     | false,false=>nw::r
     | true,false=>nw::a::r
     | false,true=>nw::b::r
     | true,true=>nw::a::b::r
   yX xS yM xL k nt pz' cws∧
   (pz0 < 64^xL.length∧∀ l < xL.length,xO pz0 l<=62∧
     xO pz0 l+xO nw.c l=xO pz l+xO (a.c&&&b.c) l):=by
 have hac_bl:=yr hwf_a
 have hbc_bl:=yr hwf_b
 have habc_lt:a.c&&&b.c < 64^xL.length:=yD hac_bl.1
 have hzc_lt:nw.c < 64^xL.length:=by
   rw [hnw_c]; cases yd<;>simp only [↓reduceIte,J]
   · exact yN (yN hwf_a.ha.1 hwf_b.ha.1) (yD hwf_a.hb.1)
   · exact yN (yD hwf_a.ha.1) (yN hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < xL.length,xO nw.c l<=1:=by
   intro l hl; rw [hnw_c]
   have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
   have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
   cases yd<;>simp only [↓reduceIte,J,yH,vi]
   · exact qt h1 h2 h3 h4
   · exact qF h1 h2 h3 h4
 have habc_le1:∀ l < xL.length,xO (a.c&&&b.c) l<=1:=by
   intro l hl; rw [yH]
   exact (zN (hac_bl.2 l hl).1 (hbc_bl.2 l hl).1).1
 have hadd:=vr xL.length pz (a.c&&&b.c) yw.1 habc_lt (fun l hl=>by
   have:=(yw.2 l hl).1; have:=habc_le1 l hl; omega)
 have hsub0:=xX xL.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
   rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
 have hcl:=zr hwf_a hwf_b yd
 have hpz0_props:∀ l < xL.length,xO ((pz+(a.c&&&b.c)) - nw.c) l<=62∧
     31<=xO ((pz+(a.c&&&b.c)) - nw.c) l∧
     xO ((pz+(a.c&&&b.c)) - nw.c) l+xO nw.c l=xO pz l+xO (a.c&&&b.c) l:=by
   intro l hl
   rw [hsub0.2 l hl,hadd.2 l hl]
   have h62:=(yw.2 l hl).1
   have h32:=hge32 l hl
   have hcz:=hzc_le1 l hl
   have hle_cz:xO (a.c&&&b.c) l<=xO nw.c l:=by rw [hnw_c]; exact hcl l hl
   omega
 have hstep_lane:∀ l (hl:l < xL.length),
     let M_l:=(xL.getD l (0,0)).1
     let lb_l:=(xL.getD l (0,0)).2
     ∃ u' tu':ℕ,∃ av':F0 ℕ,
       tu'<=vM xS nt u'∧
       yb (yl M_l) (yR M_l) u' tu' (yM M_l) av'∧
       (∀ w∈(nw::a::b::r),inAvailM M_l av' (w.tt&&&M_l))∧
       xO ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+xV (nw::r) l=32+u'+k:=by
   intro l hl
   obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
   have ha_in:a∈ws:=hperm.mem_iff.mpr (by simp)
   have hb_in:b∈ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x∈r,x∈ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:xV ws l=xO a.c l+xO b.c l+xV r l:=by
     rw [zp hperm l]; simp only [xV,jw,jW]; omega
   have hsum_nwr:xV (nw::r) l=xO nw.c l+xV r l:=by
     simp only [xV,jw,jW]
   have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
   have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
   have htu_up:tu<=vM xS nt (u+1):=by
     cases xS<;>cases nt<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   by_cases hboth0:xO a.c l=0∧xO b.c l=0
   · rcases vD av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
     · refine ⟨u+1,tu,av,htu_up,vs hr_av,?_,?_⟩
       · intro w hw; simp only [je] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact hz_in
         · rw [hwa]; exact hav_ws a ha_in
         · rw [hwb]; exact hav_ws b hb_in
         · exact hav_ws w (hr_in w hrw)
       · have hab0:xO (a.c&&&b.c) l=0:=by rw [yH,hboth0.1,hboth0.2]; rfl
         omega
     · refine ⟨u+1,tu,insert (nw.tt&&&(xL.getD l (0,0)).1) av,htu_up,vB hr_av ha' hb' hab' hz',?_,?_⟩
       · intro w hw; simp only [je] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact G (G (jl _ _))
         · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
         · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
         · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
       · have hab0:xO (a.c&&&b.c) l=0:=by rw [yH,hboth0.1,hboth0.2]; rfl
         omega
   · have hone:xO a.c l=1∨xO b.c l=1:=by omega
     have hz_in:inAvailM (xL.getD l (0,0)).1 av (nw.tt&&&(xL.getD l (0,0)).1):=by
       rcases hone with hca | hcb
       · rcases (yf _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h0]; left; simp
           · rw [yk,h0,xF]; exact hav_ws b hb_in
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h1,jr,jF,jB]; exact hav_ws b hb_in
           · rw [yk,h1,jn,yJ (by rw [jF,jB])]; right; left; rfl
       · rcases (yf _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h0]; left; simp
           · rw [yk,h0,xp]; exact hav_ws a ha_in
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h1,jF,jB]; exact hav_ws a ha_in
           · rw [yk,h1,yJ (by rw [jF,jB])]; right; left; rfl
     refine ⟨u,tu,av,htu,hr_av,?_,?_⟩
     · intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hwb | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · rw [hwb]; exact hav_ws b hb_in
       · exact hav_ws w (hr_in w hrw)
     · have hrel:=(qs hca1 hcb1).2 hone
       rw [yH] at hpz0_eq
       omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA<;>cases keepB
 · refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),heq'⟩
 · have hsb:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),?_⟩
   have hsc:xV (nw::b::r) l=xO b.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),?_⟩
   have hsc:xV (nw::a::r) l=xO a.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   have hsab:=xX xL.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
     (fun l hl=>by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',hav',?_⟩
   have hsc:xV (nw::a::b::r) l=xO a.c l+xO b.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
lemma zi {xS:B0} {M:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hL_sub:∀ p∈xL,p.1&&&M=p.1)
   {k pz:ℕ} {ws r:L0 W} {a nw:W}
   (hwf_a:WWF M xJ xL a)
   (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
   (hz_uop:nw.tt∈yR M a.tt)
   (hperm:ws.Perm (a::r))
   (yw:yX xS yM xL (k+1) true pz ws)
   (hge32:∀ l < xL.length,32<=xO pz l)
   (keepA:B0):
   let pz0:=pz - a.c
   let pz':=if keepA then pz0 - a.c else pz0
   let cws:=if keepA then nw::a::r else nw::r
   yX xS yM xL k xS pz' cws∧
   (pz0 < 64^xL.length∧∀ l < xL.length,xO pz0 l<=62∧xO pz0 l=xO pz l - xO a.c l):=by
 have hac_bl:=yr hwf_a
 have hsub0:=xX xL.length pz a.c yw.1 hac_bl.1 (fun l hl=>by
   have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
 have hstep_lane:∀ l (hl:l < xL.length),
     let M_l:=(xL.getD l (0,0)).1
     let lb_l:=(xL.getD l (0,0)).2
     ∃ u' tu':ℕ,∃ av':F0 ℕ,
       tu'<=vM xS xS u'∧
       yb (yl M_l) (yR M_l) u' tu' (yM M_l) av'∧
       (∀ w∈(nw::a::r),inAvailM M_l av' (w.tt&&&M_l))∧
       xO (pz - a.c) l+lb_l+xV (nw::r) l=32+u'+k:=by
   intro l hl
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
   have ha_in:a∈ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x∈r,x∈ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:xV ws l=xO a.c l+xV r l:=by
     rw [zp hperm l]; simp only [xV,jw,jW]
   have hsum_nwr:xV (nw::r) l=xO a.c l+xV r l:=by
     simp only [xV,jw,jW,hnw_c]
   have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
   rw [hsub0.2 l hl]
   have htu_stay:tu<=vM xS xS u:=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   have htu_noop:tu<=vM xS xS (u+1):=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   have htu_inc:tu+1<=vM xS xS (u+1):=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   by_cases hca0:xO a.c l=0
   · rcases vE (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
     · refine ⟨u+1,tu,av,htu_noop,vs hr_av,?_,by omega⟩
       intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · exact hav_ws w (hr_in w hrw)
     · refine ⟨u+1,tu+1,insert (nw.tt&&&(xL.getD l (0,0)).1) av,htu_inc,vC hr_av ha' hz',?_,by omega⟩
       intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hrw
       · exact G (G (jl _ _))
       · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
       · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
   · have hca1':xO a.c l=1:=by omega
     have hz_in:inAvailM (xL.getD l (0,0)).1 av (nw.tt&&&(xL.getD l (0,0)).1):=by
       rw [hnw_tt,vc (hL_sub _ hmem)]
       rcases (yf _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
       · right; left; rw [h0,Nat.xor_zero]
       · left; rw [h1,xE]
     refine ⟨u,tu,av,htu_stay,hr_av,?_,by omega⟩
     intro w hw; simp only [je] at hw
     rcases hw with rfl | hwa | hrw
     · exact hz_in
     · rw [hwa]; exact hav_ws a ha_in
     · exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl]; have:=(yw.2 l hl).1; omega,hsub0.2 l hl⟩⟩
 cases keepA<;>simp only [↓reduceIte,J]
 · refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl]; have:=(yw.2 l hl).1; omega,u',tu',av',htu',hr',
     fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),heq'⟩
 · have hsa:=xX xL.length (pz - a.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(yw.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',hav',?_⟩
   have hsc:xV (nw::a::r) l=xO a.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma qR {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1))
   {k ls t pz:ℕ} {nt:B0} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   (yw:yX xS yM xL (k+3) nt pz ws)
   (zh:yI (yl M) (yR M) xK ls zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k+3) (vo:t<=vS xS nt (k+3)) (hng:ws.map W.tt≠[xK]):
   ∃ c∈kidsL xS M (2^xJ.length - 1) (xW xL.length) (k+2) ⟨ls,nt,pz,ws⟩,
     ∃ zs' t',zs'.length<=k+2∧t'<=vS xS c.nt (k+2)∧
       (c.ws.map W.tt).Nodup∧(∀ w∈c.ws,WWF M xJ xL w)∧
       yX xS yM xL (k+2) c.nt c.pz c.ws∧
       yI (yl M) (yR M) xK c.ls zs' t' (c.ws.map W.tt).toFinset:=by
 have htr:=yp zh
 cases zs with
 | nil=>
   obtain ⟨x,rfl,hx⟩:=yS hnd zh
   exact absurd (by simp [hx]) hng
 | cons p zs'=>
   rcases p with ⟨vh,z⟩
   have hle':zs'.length<=k+2:=by simp only [ja] at hle; omega
   have hge32:∀ l < xL.length,32<=xO pz l:=
     (yA xL.length pz yw.1).mp (va hL_ok hnd hwf yw htr hle vo)
   let m60:=2^xJ.length - 1
   let gd:=xW xL.length
   cases vh with
   | false=>
     rcases zh with ⟨s',⟨A,xR,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
     have htl_por_trim:=vU htl_por
     let t':=min t zs'.length
     have ht'_le:t'<=vS xS nt (k+2):=by
       cases xS<;>cases nt<;>simp only [vS,↓reduceIte,J] at vo ⊢<;>omega
     have htl_tr:=yp htl_por_trim
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htr_card:=yc htl_tr
     rw [O hzr] at htr_card
     have hmem_chk:∀ (vY vX:B0) (cls cpz:ℕ) (cws:L0 W),
         (cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
         (cws.map W.tt).toFinset=insert z xR->
         (vY=true->t'=0∨cws.length=k+3)->(vX=true->cws.length=k+2)->
         ⟨cls,nt,cpz,cws⟩∈vv m60 vY vX cls nt cpz cws:=by
       intro vY vX cls cpz cws hnc hwfc hfc hT hS
       unfold vv; cases vY
       · simp only [J,↓reduceIte]
         cases vX
         · simp
         · have hd:=vq hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
           simp [hd,m60]
       · have h0:=yn hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
         simp [h0,m60]
     have ha_mem:a_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     have hb_mem:b_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     obtain ⟨wa,hwa_in,rfl⟩:=jA.mp ha_mem
     obtain ⟨wb,hwb_in,rfl⟩:=jA.mp hb_mem
     have hwab:wa≠wb:=fun he=>hab_tt (congrArg W.tt he)
     have go:∀ {d:B0} {a b:W} {l0 l1 xY:L0 W},
         ws=l0++(a::(l1++(b::xY)))->
         (ws.map W.tt).toFinset=({a.tt,b.tt}:F0 ℕ) ∪ xR->
         z∈yl M a.tt b.tt->
         (ls=0∨ls=a.tt∨ls=b.tt∨ls < z)->
         (∀ cws:L0 W,(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
           (cws.map W.tt).toFinset=insert z xR->yj d cws=m60)->
         ∃ c∈yC M m60 gd d (k+3) ws.length ls nt pz ws ws [] 0,
           ∃ zs1 t1,zs1.length<=k+2∧t1<=vS xS c.nt (k+2)∧
             (c.ws.map W.tt).Nodup∧(∀ w∈c.ws,WWF M xJ xL w)∧
             yX xS yM xL (k+2) c.nt c.pz c.ws∧
             yI (yl M) (yR M) xK c.ls zs1 t1 (c.ws.map W.tt).toFinset:=by
       intro d a b l0 l1 xY hws hset hz' hpor_ab hcut_c
       let r:=l0++l1++xY
       have hperm:ws.Perm (a::b::r):=by
         rw [hws]
         have p1:(l0++(a::(l1++(b::xY)))).Perm (a::(l0++(l1++(b::xY)))):=List.perm_middle
         have p2:(l0++(l1++(b::xY))).Perm (b::(l0++l1++xY)):=by
           simpa [xq] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=xY))
         exact p1.trans (p2.cons a)
       have hnd_abr:((a::b::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
       have ha_nr:a.tt∉r.map W.tt:=fun hm=>(jd.mp hnd_abr).1 (jK _ hm)
       have hb_nr:b.tt∉r.map W.tt:=(jd.mp (jd.mp hnd_abr).2).1
       have hr_nd:(r.map W.tt).Nodup:=(jd.mp (jd.mp hnd_abr).2).2
       have hab':a.tt≠b.tt:=fun he=>(jd.mp hnd_abr).1 (by simp [he])
       have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
       have hwf_a:WWF M xJ xL a:=hwf a (hperm.mem_iff.mpr (by simp))
       have hwf_b:WWF M xJ xL b:=hwf b (hperm.mem_iff.mpr (by simp))
       have hwf_r:∀ w∈r,WWF M xJ xL w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
       have hz_props:=Y.mp hz'
       have hfr:yQ M z ws=true:=
         zo hz_props.2.1 hz_props.2.2 (fun hm=>hout (jq.mpr hm))
       have hpor_b:qv ls a.tt b.tt z=true:=am ls a.tt b.tt z hpor_ab
       have hz_op:∃ yd:B0,z=if yd then a.tt|||b.tt else a.tt&&&b.tt:=by
         simp only [H,N] at hz_props
         rcases hz_props.1 with h | h
         · exact ⟨false,h⟩
         · exact ⟨true,h⟩
       obtain ⟨yd,hz_eq⟩:=hz_op
       let zlo:=if yd then a.lo|||b.lo else a.lo&&&b.lo
       let zhi:=if yd then a.hi|||b.hi else a.hi&&&b.hi
       let zs1:=zlo^^^zhi
       let zs0:=zlo&&&zs1
       let za:=if yd then a.a&&&b.a else a.a|||b.a
       let zb:=if yd then a.b|||b.b else a.b&&&b.b
       let zc:=za|||zb
       let nw:W:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
       have hwf_nw:WWF M xJ xL nw:=by
         cases yd<;>simp only [↓reduceIte,J] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
         · subst hz_eq; exact au hwf_a hwf_b
         · subst hz_eq; exact aI hwf_a hwf_b
       have henne:∀ v,v∈r.map W.tt↔v∈xR∧v≠a.tt∧v≠b.tt:=by
         intro v
         have hbase:(ws.map W.tt).toFinset=insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
           ext x; simp [(hperm.map W.tt).mem_iff]
         have he:v∈insert a.tt (insert b.tt (r.map W.tt).toFinset)↔v∈({a.tt,b.tt}:F0 ℕ) ∪ xR:=by
           rw [← hbase,← hset]
         simp only [H,xj,N,jq] at he
         constructor
         · intro hv
           have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
           have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
           rcases he.mp (G (G hv)) with (h | h) | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact ⟨hr,h1,h2⟩
         · rintro ⟨hv,h1,h2⟩
           rcases he.mpr (G hv) with h | h | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact hr
       let keepA:B0:=decide (a.tt∈xR)
       let keepB:B0:=decide (b.tt∈xR)
       let pz0:=(pz+(a.c&&&b.c)) - nw.c
       have hli:=zj (nw:=nw) yd hwf_a hwf_b hz_eq rfl hz' hperm yw hge32 keepA keepB
       have hstep_inv:=hli.1
       have hpz0_lt:=hli.2.1
       have h_cws_def:∃ cws cpz,
           cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r)∧
           cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c)∧
           (cws.map W.tt).Nodup∧(∀ w∈cws,WWF M xJ xL w)∧
           (cws.map W.tt).toFinset=insert z xR∧cws.length<=k+3:=by
         have hz_nr:z∉r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
         have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
         have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
         cases hka:keepA<;>cases hkb:keepB
         · have ha':a.tt∉xR:=by simpa [keepA] using hka
           have hb':b.tt∉xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::r).map W.tt).Nodup:=jd.mpr ⟨hz_nr,hr_nd⟩
           have hfs_c:((nw::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | ⟨hv,_,_⟩); exact V rfl; exact G hv
             · rintro (rfl | hv); exact V rfl
               exact G ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
           have hlen_c:(nw::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∉xR:=by simpa [keepA] using hka
           have hb':b.tt∈xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::b::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_nb,hz_nr],jd.mpr ⟨hb_nr,hr_nd⟩⟩
           have hfs_c:((nw::b::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G hb'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h2:v=b.tt
               · exact G (V h2)
               · exact G (G ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
           have hlen_c:(nw::b::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∈xR:=by simpa [keepA] using hka
           have hb':b.tt∉xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::a::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_na,hz_nr],jd.mpr ⟨ha_nr,hr_nd⟩⟩
           have hfs_c:((nw::a::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G ha'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h1:v=a.tt
               · exact G (V h1)
               · exact G (G ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
           have hlen_c:(nw::a::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∈xR:=by simpa [keepA] using hka
           have hb':b.tt∈xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::a::b::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],jd.mpr ⟨by simp [hab',ha_nr],jd.mpr ⟨hb_nr,hr_nd⟩⟩⟩
           have hfs_c:((nw::a::b::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G ha'; exact G hb'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h1:v=a.tt
               · exact G (V h1)
               · by_cases h2:v=b.tt
                 · exact G (G (V h2))
                 · exact G (G (G ⟨hv,h1,h2⟩))
           have hlen_c:(nw::a::b::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; rcases je.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
       obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
       have hstep_inv':yX xS yM xL (k+2) nt cpz cws:=by rw [hcws_eq,hcpz_eq]; exact hstep_inv
       have hcpz_gd:cpz&&&gd=gd:=va hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle' ht'_le
       have hpz0_gd:pz0&&&gd=gd:=by
         rw [yA xL.length pz0 hpz0_lt]
         intro l hl
         have h32c:=(yA xL.length cpz hstep_inv'.1).mp hcpz_gd l hl
         have hsub_le:xO cpz l<=xO pz0 l:=by
           rw [hcpz_eq]
           have hac_bl:=yr hwf_a; have hbc_bl:=yr hwf_b
           have h31:∀ j < xL.length,31<=xO pz0 j:=by
             intro j hj
             have hq:xO pz0 j+xO nw.c j=xO pz j+xO (a.c&&&b.c) j:=(hli.2.2 j hj).2
             have:=hge32 j hj; have:=(yr hwf_nw).2 j hj |>.1; omega
           cases keepA<;>cases keepB
           · exact le_refl _
           · rw [(xX xL.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
           · rw [(xX xL.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
           · have hsa:=xX xL.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
             have hsab:=xX xL.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
               rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
             rw [hsab.2 l hl,hsa.2 l hl]; omega
         omega
       have ay:yj d cws=m60:=hcut_c cws hnc hwfc hfc
       have hbase_cut:I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY)=yj d r:=by
         simp [r,zI,xC]
       have hbin:⟨z,nt,cpz,cws⟩∈yT M m60 gd d (k+3) ws.length ls nt pz ws a b (yO d a) (yO d b)
           (I (I 0 (yj d l0)) (yj d l1)) r xY yd:=by
         unfold yT
         have hpor':qv ls a.tt b.tt (if yd then I a.tt b.tt else U a.tt b.tt)=true:=by
           cases yd<;>simp only [↓reduceIte,J] at hz_eq ⊢<;>simpa [yG,ye,← hz_eq] using hpor_b
         have hfr':yQ M (if yd then I a.tt b.tt else U a.tt b.tt) ws=true:=by
           cases yd<;>simp only [↓reduceIte,J] at hz_eq ⊢<;>simpa [yG,ye,← hz_eq] using hfr
         simp only [hpor',jt,J,↓reduceIte,hfr']
         have hcond_pz0:F (U pz0 gd) gd=true:=jv.mpr hpz0_gd
         have hbase_eq:I (I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY)) (if d then zs1 else zs0)=
             yO d nw|||yj d r:=by
           rw [hbase_cut,ye,jn]; cases d<;>rfl
         have hnw_eq:(⟨if yd then I a.tt b.tt else U a.tt b.tt,
             if yd then I a.lo b.lo else U a.lo b.lo,
             if yd then I a.hi b.hi else U a.hi b.hi,
             U (if yd then I a.lo b.lo else U a.lo b.lo) (jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)),
             jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi),
             if yd then U a.a b.a else I a.a b.a,
             if yd then I a.b b.b else U a.b b.b,
             I (if yd then U a.a b.a else I a.a b.a) (if yd then I a.b b.b else U a.b b.b)⟩:W)=nw:=by
           cases yd<;>simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
         have hz_if:(if yd then I a.tt b.tt else U a.tt b.tt)=z:=by
           cases yd<;>simp [hz_eq]
         have hpz0_if:js (xG pz (U a.c b.c)) (I (if yd then U a.a b.a else I a.a b.a) (if yd then I a.b b.b else U a.b b.b))=pz0:=by
           cases yd<;>rfl
         simp only [hpz0_if,hcond_pz0,jt,J,↓reduceIte]
         have hbase_if:I (I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY))
             (if d then jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)
              else U (if yd then I a.lo b.lo else U a.lo b.lo) (jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)))=
             yO d nw|||yj d r:=by
           cases yd<;>simpa [zlo,zhi,zs1,zs0,yG,ye,zE] using hbase_eq
         rw [hnw_eq,hz_if,hbase_if]
         simp only [jU]
         cases hka:keepA<;>cases hkb:keepB<;>simp only [hka,hkb] at hcws_eq hcpz_eq
         · subst hcws_eq; subst hcpz_eq
           left; left; left
           have hle_b:jD (js ws.length 1) (k+3)=true:=xc.mpr (by change ws.length - 1<=k+3; simp at hlen_c; omega)
           have hcut_b:F (yO d nw|||yj d r) m60=true:=by simpa [jv,yF] using ay
           simp only [hle_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk false (d&&F ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; right
           have hle_b:jD ws.length (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js pz0 b.c) gd) gd=true:=jv.mpr hcpz_gd
           have hcut_b:F (I (yO d nw|||yj d r) (yO d b)) m60=true:=by
             rw [jv,ye,← ay,yF,yF]
             apply X; intro i; simp only [jz]
             cases (yO d nw).testBit i<;>cases (yj d r).testBit i<;>cases (yO d b).testBit i<;>rfl
           simp only [hle_b,hgd_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk (d&&F ws.length (k+3)) (d&&F (jc ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; left; right
           have hle_b:jD ws.length (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js pz0 a.c) gd) gd=true:=jv.mpr hcpz_gd
           have hcut_b:F (I (yO d nw|||yj d r) (yO d a)) m60=true:=by
             rw [jv,ye,← ay,yF,yF]
             apply X; intro i; simp only [jz]
             cases (yO d nw).testBit i<;>cases (yj d r).testBit i<;>cases (yO d a).testBit i<;>rfl
           simp only [hle_b,hgd_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk (d&&F ws.length (k+3)) (d&&F (jc ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           right
           have hle_b:jD (jc ws.length) (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js (js pz0 a.c) b.c) gd) gd=true:=jv.mpr hcpz_gd
           simp only [hle_b,hgd_b,xn,↓reduceIte]
           exact hmem_chk (d&&F (jc ws.length) (k+3)) (d&&F (jc (jc ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
       have hmem_out:⟨z,nt,cpz,cws⟩∈yC M m60 gd d (k+3) ws.length ls nt pz ws ws [] 0:=by
         have htmp:⟨z,nt,cpz,cws⟩∈yC M m60 gd d (k+3) ws.length ls nt pz ws (l0++(a::(l1++(b::xY)))) [] 0:=by
           apply zw l0 [] 0 l1 xY ⟨z,nt,cpz,cws⟩
           have hrEq:qr (l0.reverse++[]) l1.reverse xY=r:=by simp [qr,r]
           rw [hrEq]
           cases yd
           · exact V hbin
           · exact G hbin
         rwa [← hws] at htmp
       exact ⟨⟨z,nt,cpz,cws⟩,hmem_out,zs',t',hle',ht'_le,hnc,hwfc,hstep_inv',hfc ▸ htl_por_trim⟩
     have hpor_pair:ls=0∨ls=wa.tt∨ls=wb.tt∨ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       · exact V h0
       · simp only [H,N] at hm
         rcases hm with h | h
         · exact G (V h)
         · exact G (G (V h))
       · exact G (G (G hlt))
     unfold kidsL; simp only [qU]
     cases hnt:nt
     · simp only [xi,↓reduceIte]
       have ht0:t=0:=by simp [vS,hnt] at vo; omega
       have ht'0:t'=0:=by simp [t',ht0]
       have hcut0:F (yj false ws) (2^xJ.length - 1)=true:=
         jv.mpr (yn hp hnd hwf htr hle (V ht0))
       simp only [hcut0,↓reduceIte]
       have hcut_child:∀ (cws:L0 W),(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
           (cws.map W.tt).toFinset=insert z xR->yj false cws=m60:=
         fun cws hnc hwfc hfc=>yn hp hnc hwfc (hfc ▸ htl_tr) hle' (V ht'0)
       obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
       · simpa only [m60,gd,hnt] using go hws hs hz hpor_pair hcut_child
       · simpa only [m60,gd,hnt] using go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
     · simp only [jt,J,↓reduceIte]
       split_ifs with htight hcut0
       · have hlen_t:ws.length=k+4:=jv.mp htight
         have hcut_child:∀ (cws:L0 W),(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
             (cws.map W.tt).toFinset=insert z xR->yj false cws=m60:=by
           intro cws hnc hwfc hfc
           have hwr:ws.length<=xR.card+2:=by
             rw [← jm W.tt,← jb hnd,hs]
             have h1:=jC ({wa.tt,wb.tt}:F0 ℕ) xR
             have h2:=jG wa.tt {wb.tt}; simp at h2; omega
           have hclen:cws.length=k+3:=by
             rw [← jm W.tt,← jb hnc,hfc,O hzr]; omega
           exact yn hp hnc hwfc (hfc ▸ htl_tr) hle' (G hclen)
         obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
         · simpa only [m60,gd,hnt] using go hws hs hz hpor_pair hcut_child
         · simpa only [m60,gd,hnt] using go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
       · exfalso
         have h0:=yn hp hnd hwf htr hle (G (jv.mp htight))
         simp [h0] at hcut0
       · obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
         · obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>yU hp hwfc (hfc ▸ htl_tr))
           exact ⟨c,List.mem_append_left _ (by simpa only [m60,gd,hnt] using hc),rest_ex⟩
         · obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto)
             (fun _ _ hwfc hfc=>yU hp hwfc (hfc ▸ htl_tr))
           exact ⟨c,List.mem_append_left _ (by simpa only [m60,gd,hnt] using hc),rest_ex⟩
   | true=>
     rcases zh with ⟨ht1,s',⟨A,xR,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
     have hnt_t:nt=true:=by
       cases nt
       · simp [vS] at vo; omega
       · rfl
     subst hnt_t
     have htl_por_trim:=vU htl_por
     let t':=min (t - 1) zs'.length
     have ht'_le:t'<=vS xS xS (k+2):=by
       cases xS<;>simp only [vS,↓reduceIte,J] at vo ⊢<;>omega
     have htl_tr:=yp htl_por_trim
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htr_card:=yc htl_tr
     rw [O hzr] at htr_card
     have hmem_chk:∀ (vY vX:B0) (cls cpz:ℕ) (cws:L0 W),
         (cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
         (cws.map W.tt).toFinset=insert z xR->
         (vY=true->t'=0∨cws.length=k+3)->(vX=true->cws.length=k+2)->
         ⟨cls,xS,cpz,cws⟩∈vv m60 vY vX cls xS cpz cws:=by
       intro vY vX cls cpz cws hnc hwfc hfc hT hS
       unfold vv; cases vY
       · simp only [J,↓reduceIte]
         cases vX
         · simp
         · have hd:=vq hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
           simp [hd,m60]
       · have h0:=yn hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
         simp [h0,m60]
     have ha_mem:a_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=jA.mp ha_mem
     have hz_props:=Y.mp hz
     have hzeq:z=M^^^a.tt:=N.mp hz_props.1
     have hws_le:ws.length<=k+3:=by
       rw [← jm W.tt,← jb hnd,hs]
       have:=jC ({a.tt}:F0 ℕ) xR; rw [jk] at this; omega
     have hfr:yQ M z ws=true:=
       zo hz_props.2.1 hz_props.2.2 (fun hm=>hout (jq.mpr hm))
     have hpor_u:zA ls a.tt z=true:=az ls a.tt z (by
       rcases hpor_c with h0 | hm | hlt
       · exact V h0
       · exact G (V (N.mp hm))
       · exact G (G hlt))
     obtain ⟨l0,xY,hws⟩:=List.append_of_mem ha_in
     let r:=l0++xY
     have hperm:ws.Perm (a::r):=by rw [hws]; exact List.perm_middle
     have hnd_ar:((a::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
     have ha_nr:a.tt∉r.map W.tt:=(jd.mp hnd_ar).1
     have hr_nd:(r.map W.tt).Nodup:=(jd.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:WWF M xJ xL a:=hwf a ha_in
     have hwf_r:∀ w∈r,WWF M xJ xL w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:W:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:WWF M xJ xL nw:=by
       subst hzeq
       exact aw (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v∈r.map W.tt↔v∈xR∧v≠a.tt:=by
       intro v
       have hbase:(ws.map W.tt).toFinset=insert a.tt (r.map W.tt).toFinset:=by
         ext x; simp [(hperm.map W.tt).mem_iff]
       have he:v∈insert a.tt (r.map W.tt).toFinset↔v∈({a.tt}:F0 ℕ) ∪ xR:=by rw [← hbase,← hs]
       simp only [H,xj,N,jq] at he
       constructor
       · intro hv; have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
         rcases he.mp (G hv) with h1 | hr
         · exact absurd h1 hne
         · exact ⟨hr,hne⟩
       · rintro ⟨hv,hne⟩
         rcases he.mpr (G hv) with h1 | hr
         · exact absurd h1 hne
         · exact hr
     let keepA:B0:=decide (a.tt∈xR)
     have hli:=zi (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm yw hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z∉r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map W.tt).Nodup:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · exact jd.mpr ⟨hz_nr,hr_nd⟩
       · exact jd.mpr ⟨by simp [nw,hz_na,hz_nr],jd.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w∈cws,WWF M xJ xL w:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · intro w hw; rcases je.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
       · intro w hw; rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
     have hfc:(cws.map W.tt).toFinset=insert z xR:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · have ha':a.tt∉xR:=by simpa [keepA] using hka
         ext v; simp only [jw,jT,H,jq,henne,nw]
         constructor
         · rintro (rfl | ⟨hv,_⟩); exact V rfl; exact G hv
         · rintro (rfl | hv); exact V rfl; exact G ⟨hv,fun h=>ha' (h ▸ hv)⟩
       · have ha':a.tt∈xR:=by simpa [keepA] using hka
         ext v; simp only [jw,jT,H,jq,henne,nw]
         constructor
         · rintro (rfl | rfl | ⟨hv,_⟩); exact V rfl; exact G ha'; exact G hv
         · rintro (rfl | hv); exact V rfl
           by_cases h1:v=a.tt
           · exact G (V h1)
           · exact G (G ⟨hv,h1⟩)
     have hlen_c:cws.length<=k+3:=by
       rw [← jm W.tt,← jb hnd_c,hfc,O hzr]; omega
     have hcpz_gd:cpz&&&gd=gd:=va hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle' ht'_le
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
       rw [yA xL.length (pz - a.c) hpz0_lt]
       intro l hl
       have h32c:=(yA xL.length cpz hstep_inv.1).mp hcpz_gd l hl
       cases hka:keepA<;>simp only [cpz,hka,↓reduceIte,J] at h32c
       · exact h32c
       · have hac_bl:=yr hwf_a
         have hsa:=xX xL.length (pz - a.c) a.c hpz0_lt hac_bl.1
           (fun j hj=>by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
         rw [hsa.2 l hl] at h32c; omega
     have ay:yj true cws=m60:=yU hp hwfc (hfc ▸ htl_tr)
     have hbase_cut:I (I 0 (yj true l0)) (yj true xY)=yj true r:=by
       simp [r,zI]
     have hun:⟨z,xS,cpz,cws⟩∈vp xS M m60 gd (k+3) ws.length ls pz ws a (I 0 (yj true l0)) r xY:=by
       unfold vp
       have hpor':zA ls a.tt (jH M a.tt)=true:=by simpa [zE,← hzeq] using hpor_u
       have hpz0':F (U (js pz a.c) gd) gd=true:=jv.mpr hpz0_gd
       have hfr':yQ M (jH M a.tt) ws=true:=by simpa [zE,← hzeq] using hfr
       simp only [hpor',jt,J,↓reduceIte,hpz0',hfr',jU]
       have hnw_eq:(⟨jH M a.tt,jH m60 a.lo,jH m60 a.hi,U a.hi a.s1,a.s1,a.b,a.a,a.c⟩:W)=nw:=by
         simp [nw,hzeq]
       have hbase_eq:I (I (I 0 (yj true l0)) (yj true xY)) a.s1=yO true nw|||yj true r:=by
         rw [hbase_cut,ye,jn]; rfl
       rw [hnw_eq,hbase_eq,show jH M a.tt=z from hzeq.symm]
       cases hka:keepA<;>simp only [cws,cpz,hka,↓reduceIte,J] at hnd_c hwfc hfc hlen_c hcpz_gd ay ⊢
       · left
         have hle_b:jD ws.length (k+3)=true:=xc.mpr hws_le
         have hcut_b:F (yO true nw|||yj true r) m60=true:=by simpa [jv,yF] using ay
         simp only [hle_b,hcut_b,xn,↓reduceIte]
         exact hmem_chk (!xS||F ws.length (k+3)) (xS&&F (jc ws.length) (k+3)) z (pz - a.c) (nw::r) hnd_c hwfc hfc
           (fun h=>by
                        cases xS<;>simp only [xi,jt,Bool.false_or,Bool.true_or,vS,↓reduceIte,J] at h vo ht'_le ⊢
                        · left; omega
                        · right; have heq:=jv.mp h; simp; omega)
           (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
       · right
         have hle_b:jD (jc ws.length) (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
         have hgd_b:F (U (js (js pz a.c) a.c) gd) gd=true:=jv.mpr hcpz_gd
         simp only [hle_b,hgd_b,xn,↓reduceIte]
         exact hmem_chk (!xS||F (jc ws.length) (k+3)) (xS&&F (jc (jc ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) hnd_c hwfc hfc
           (fun h=>by
                        cases xS<;>simp only [xi,jt,Bool.false_or,Bool.true_or,vS,↓reduceIte,J] at h vo ht'_le ⊢
                        · left; omega
                        · right; have heq:=jv.mp h; simp; omega)
           (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
     have hmem_un:⟨z,xS,cpz,cws⟩∈zH xS M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
       have htmp:⟨z,xS,cpz,cws⟩∈zH xS M m60 gd (k+3) ws.length ls pz ws (l0++(a::xY)) [] 0:=by
         apply qw l0 [] 0 xY ⟨z,xS,cpz,cws⟩
         simpa [r] using hun
       rwa [← hws] at htmp
     unfold kidsL; simp only [qU,jt,J,↓reduceIte]
     have hne_cap:F ws.length (k+4)=false:=by
       cases hb:F ws.length (k+4)
       · rfl
       · have:=jv.mp hb; omega
     simp only [hne_cap,J,↓reduceIte]
     exact ⟨⟨z,xS,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',t',hle',ht'_le,hnd_c,hwfc,hstep_inv,hfc ▸ htl_por_trim⟩
theorem qo {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (ht0:xK≠0) (ht1:xK≠M)
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1)):
   ∀ (k ls:ℕ) (nt:B0) (pz t:ℕ) (zs:L0 (B0 × ℕ)) (ws:L0 W),
     (ws.map W.tt).Nodup->(∀ w∈ws,WWF M xJ xL w)->
     yX xS yM xL k nt pz ws->
     yI (yl M) (yR M) xK ls zs t (ws.map W.tt).toFinset->
     zs.length<=k->t<=vS xS nt k->
     noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) k ls nt pz ws=true:=by
 intro k; induction k with
 | zero=>
   intro ls nt pz t zs ws hnd _ _ zh hle _
   have hz0:zs=[]:=jX (by omega)
   subst hz0
   obtain ⟨x,rfl,hx⟩:=yS hnd zh
   simp [noptF,qm,hx]
 | succ k ih=>
   cases k with
   | zero=>
     intro ls nt pz t zs ws hnd _ _ zh hle vo
     have hnt0:nt=false->t=0:=fun h=>by simp [vS,h] at vo; omega
     exact vL hnd hnt0 (yp zh) hle
   | succ k=>
     cases k with
     | zero=>
       intro ls nt pz t zs ws hnd hwf _ zh hle vo
       have hnt0:nt=false->t=0:=fun h=>by simp [vS,h] at vo; omega
       exact zW hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 hnt0 (yp zh) hle
     | succ k=>
       intro ls nt pz t zs ws hnd hwf yw zh hle vo
       change qL xS M xK (2^xJ.length - 1) (xW xL.length) (k+2)
         (noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) (k+2)) ls nt pz ws=true
       have hst:=qM xS M xK (2^xJ.length - 1) (xW xL.length) (k+2)
         (noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) (k+2)) ⟨ls,nt,pz,ws⟩
       rw [hst,jE]
       by_cases hg:ws.map W.tt=[xK]
       · left; simp [qm,hg]
       · right; rw [jQ]
         obtain ⟨c,hc,zs',t',hle',ht'_le,hnc,hwfc,hinvc,hporc⟩:=
           qR hp hL_ok hnd hwf yw zh hle vo hg
         exact ⟨c,hc,ih c.ls c.nt c.pz t' zs' c.ws hnc hwfc hinvc hporc hle' ht'_le⟩
lemma zJ (tt:ℕ) (xL:L0 (ℕ × ℕ)):
   zF (vj tt xL) xL.length (fun l=>tt&&&(xL.getD l (0,0)).1=0):=by
 induction xL with
 | nil=>exact ⟨by simp [vj],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   unfold vj
   have hbit:(if F (U tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; have:=ih.1; omega
   · cases l with
     | zero=>
       rw [yv]; simp only [xt]
       have hm:((if F (U tt p.1) 0 then 1 else 0)+64*vj tt xR) % 64=
           (if F (U tt p.1) 0 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he=>?_⟩
       simpa [jv,yG] using he
     | succ l=>
       rw [yy]
       have hd:((if F (U tt p.1) 0 then 1 else 0)+64*vj tt xR) / 64=
           vj tt xR:=by omega
       rw [hd]; simpa [xr] using ih.2 l (jN hl)
lemma zK (tt:ℕ) (xL:L0 (ℕ × ℕ)):
   zF (vx tt xL) xL.length (fun l=>tt&&&(xL.getD l (0,0)).1=(xL.getD l (0,0)).1):=by
 induction xL with
 | nil=>exact ⟨by simp [vx],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   unfold vx
   have hbit:(if F (U tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; have:=ih.1; omega
   · cases l with
     | zero=>
       rw [yv]; simp only [xt]
       have hm:((if F (U tt p.1) p.1 then 1 else 0)+64*vx tt xR) % 64=
           (if F (U tt p.1) p.1 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he=>?_⟩
       simpa [jv,yG] using he
     | succ l=>
       rw [yy]
       have hd:((if F (U tt p.1) p.1 then 1 else 0)+64*vx tt xR) / 64=
           vx tt xR:=by omega
       rw [hd]; simpa [xr] using ih.2 l (jN hl)
lemma qS {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {ws:L0 W} (hwf:∀ w∈ws,WWF M xJ xL w) (hlen:ws.length<=63):
   sumC ws < 64^xL.length∧
   ∀ l < xL.length,xO (sumC ws) l=xV ws l∧xV ws l<=ws.length:=by
 induction ws with
 | nil=>
   exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [sumC,xV,ve],by simp [xV]⟩⟩
 | cons w xR ih=>
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [ja] at hlen; omega)
   have hc_bl:=yr hwf_w
   have hadd:=vr xL.length w.c (sumC xR) hc_bl.1 hlt_r (fun l hl=>by
     have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
     simp only [ja] at hlen; omega)
   refine ⟨hadd.1,fun l hl=>?_⟩
   change xO (w.c+sumC xR) l=xO w.c l+xV xR l∧
     xO w.c l+xV xR l<=xR.length+1
   rw [hadd.2 l hl,(hl_r l hl).1]
   have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
   exact ⟨rfl,by omega⟩
lemma qP {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (h:qO M xJ xL w=true):WWF M xJ xL w:=by
 unfold qO at h
 simp only [xk,xh,jv,yG,ye,zE] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 · rw [ha]; exact zJ w.tt xL
 · rw [hb]; exact zK w.tt xL
def avMOf (yz:L0 ℕ) (M:ℕ):F0 ℕ:=
 (yz.map (·&&&M)).toFinset.filter (fun w=>w≠0∧w≠M)
theorem vA (xS:B0) {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,¬ yi (yl p.1) (yR p.1) (xM&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF xS M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   ¬ yi (yl M) (yR M) (xM&&&M) K (vS xS true K) (avMOf yz M):=by
 have testBit_CELL:∀ r:ℕ,xP.testBit r=decide (r < NM):=fun r=>by
   rw [hCELL,ji]
 unfold checkNode at hchk
 simp only [xk,xh,jv,xc,yG,zE,
   decide_eq_true_eq,xm,jE,List.contains_iff_mem,ak] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:xK≠0:=fun he=>by simp [he] at ht0_b
 have ht1:xK≠M:=fun he=>by simp [he] at ht1_b
 let xJ:=zf M xK (xH NM)
 have hpairs:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=qB M xK (xH NM)
 have hL_props:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1):=by
   intro p hp
   obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
   have htp_eq:xK&&&p.1=xM&&&p.1:=by
     rw [ht_eq,jF,jr M p.1,hp_sub]
   refine ⟨hp_sub,?_,?_,hp1,?_⟩
   · rw [htp_eq]; intro he; simp [he] at htp0
   · rw [htp_eq]; intro he; simp [he] at htp1
   · rw [htp_eq]; exact hL p hp
 have hL_bnd:∀ p∈xL,1<=p.2∧p.2<=31:=by
   intro p hp; have hc:=hL_chk p hp; exact ⟨hc.1.2,hc.2⟩
 intro hb
 rw [← ht_eq] at hb
 obtain ⟨zs,hzs_le,S,hS_sub,zh⟩:=qq hb
 let l:=inpw.filter (fun w=>decide (w.tt∈S))
 have hl_sub:l∈inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map W.tt).Nodup:=
   hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
 have hwf_l:∀ w∈l,WWF M xJ xL w:=fun w hw=>
   qP (hwf_inpw w (xg.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset=S:=by
   ext x; simp only [l,jq,jA,xg,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
   · intro hxS
     have hx_av:=hS_sub hxS
     simp only [avMOf,Y,jq,jA] at hx_av
     rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
     rcases hcov_inpw u hu_in with (h0 | h1) | hmem
     · exact absurd h0 hx0
     · exact absurd h1 hx1
     · obtain ⟨w,hw_in,hw_tt⟩:=jA.mp hmem
       exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':yI (yl M) (yR M) xK 0 zs (vS xS true K) (l.map W.tt).toFinset:=hl_fs ▸ zh
 have htr':=yp hpor'
 have hcard_l:l.length<=K+1:=by
   have:=yc htr'
   rw [jb hl_nd,jm] at this; omega
 have hbi:=zv K xL hK15 hL_bnd
 have hsc:=qS hwf_l (by omega)
 have hsub_bi:=xX xL.length (yK K xL) (sumC l) hbi.1 hsc.1 (fun idx hidx=>by
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have:=hL_bnd _ hmem
   rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
 have hinv_l:yX xS (avMOf yz) xL K true (binit - sumC l) l:=by
   rw [hbinit]
   refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have hlp:=hL_props _ hmem
   have hlb:=hL_bnd _ hmem
   rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
   have hsl:=(hsc.2 idx hidx).2
   refine ⟨by omega,0,0,avMOf yz (xL.getD idx (0,0)).1,by cases xS<;>simp [vM],Finset.Subset.refl _,?_,by omega⟩
   intro w hw
   have hw_inpw:w∈inpw:=(xg.mp hw).1
   obtain ⟨u,hu_in,hu_eq⟩:=jA.mp (hsub_inpw w hw_inpw)
   have hwm:w.tt&&&(xL.getD idx (0,0)).1=u&&&(xL.getD idx (0,0)).1:=by
     rw [← hu_eq,jF,jr M _,hlp.1]
   rw [hwm]
   by_cases h0:u&&&(xL.getD idx (0,0)).1=0
   · exact V h0
   · by_cases h1:u&&&(xL.getD idx (0,0)).1=(xL.getD idx (0,0)).1
     · exact G (V h1)
     · exact G (G (Y.mpr ⟨jq.mpr (jA.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - sumC l)&&&xQ=xQ:=by
   rw [hguard]; exact va hL_props hl_nd hwf_l hinv_l htr' hzs_le (le_refl _)
 have hne:l.isEmpty=false:=by
   cases hl:l
   · exfalso
     have h1:=yU hpairs hwf_l htr'
     rw [hl,vn] at h1
     have hp_pos:0 < xJ.length:=by
       have hpos:∃ b < NM,M.testBit b=true∧xK.testBit b=true:=by
         by_contra hall; push Not at hall
         apply ht0; apply X; intro b
         rw [Nat.zero_testBit]
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · exact xz.mpr (hall b hb' hMb)
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       have hneg:∃ b < NM,M.testBit b=true∧xK.testBit b=false:=by
         by_contra hall; push Not at hall
         apply ht1; apply X; intro b
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · have htb:xK.testBit b=true:=by
               cases h:xK.testBit b
               · exact absurd h (hall b hb' hMb)
               · rfl
             rw [htb,hMb]
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       obtain ⟨p,hp1,hp2,hp3⟩:=hpos
       obtain ⟨q,hq1,hq2,hq3⟩:=hneg
       have hmem:(p,q)∈xJ:=by
         simp only [xJ,zf,List.mem_flatMap,jA,xg,List.mem_range,
           xk,xh]
         exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
       exact List.length_pos_of_mem hmem
     have hpow:1 < 2^xJ.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
     omega
   · rfl
 have hok:okRoot m60 xQ binit K l=true:=by
   unfold okRoot
   simp only [hne,xi,Bool.true_and,xk,xc,jv,yG]
   refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
   · rw [hm60]
     cases hlen:F l.length (K+1)
     · simp only [xi]; exact yU hpairs hwf_l htr'
     · simp only [jt]; exact yn hpairs hl_nd hwf_l htr' hzs_le (G (jv.mp hlen))
   · split_ifs with h
     · rw [hm60]; exact vq hpairs hl_nd hwf_l htr' hzs_le h
     · rfl
 have hl_root:l∈inpw.sublists.filter (okRoot m60 xQ binit K):=xg.mpr ⟨hl_sub,hok⟩
 have h1:=qo ht0 ht1 hpairs hL_props K 0 true (binit - sumC l) (vS xS true K) zs l hl_nd hwf_l hinv_l hpor' hzs_le (le_refl _)
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=xm.mp hRoots ⟨0,true,js binit (sumC l),l⟩ (jA.mpr ⟨l,hl_root,rfl⟩)
 change !noptF xS M xK ngoal m60 xQ K 0 true (binit - sumC l) l=true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submat {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,SubRefute xM (avMOf yz) p.1 (p.2 - 1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF true M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   SubRefute xM (avMOf yz) M K:=
 vA true hCELL hchk hL hRoots
theorem prove_submat1 {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,SubRefute1 xM (avMOf yz) p.1 (p.2 - 1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF false M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   SubRefute1 xM (avMOf yz) M K:=
 vA false hCELL hchk hL hRoots
theorem empty_submat {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   (M t n q g b k:ℕ) (L:L0 (ℕ × ℕ)) (ws:L0 W)
   (hc:checkNode NM xP xM yz M t n q g b k L ws=true)
   (hl:∀ v∈L,SubRefute xM (avMOf yz) v.1 (v.2 - 1))
   (he:(ws.sublists.filter (okRoot q g b k)).isEmpty=true):
   SubRefute xM (avMOf yz) M k:=by
 apply prove_submat hCELL hc hl
 cases eq:ws.sublists.filter (okRoot q g b k) with
 | nil=>rfl
 | cons _ _=>simp [eq] at he
theorem empty_submat1 {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   (M t n q g b k:ℕ) (L:L0 (ℕ × ℕ)) (ws:L0 W)
   (hc:checkNode NM xP xM yz M t n q g b k L ws=true)
   (hl:∀ v∈L,SubRefute1 xM (avMOf yz) v.1 (v.2 - 1))
   (he:(ws.sublists.filter (okRoot q g b k)).isEmpty=true):
   SubRefute1 xM (avMOf yz) M k:=by
 apply prove_submat1 hCELL hc hl
 cases eq:ws.sublists.filter (okRoot q g b k) with
 | nil=>rfl
 | cons _ _=>simp [eq] at he
end LaneSoundness
section CircBridge
def qe:GateOp->B0
 | .not=>true
 | _=>false
def notCountG (gs:L0 Gate):ℕ:=
 (gs.filter fun g=>qe g.op).length
lemma ar:notCountG []=0:=rfl
lemma qp (g:Gate) (gs:L0 Gate):
   notCountG (g::gs)=(qe g.op).toNat+notCountG gs:=by
 rcases g with ⟨op,ins⟩
 unfold notCountG
 cases op<;>simp [qe]
 omega
lemma notCountG_eq_notCount (C:Circuit):
   notCountG C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold notCountG PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op<;>rfl
lemma zl (gs:L0 Gate):notCountG gs<=gs.length:=
 List.length_filter_le _ gs
def step (w:L0 B0) (g:Gate):L0 B0:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def beh (W:L0 (L0 B0)) (i:ℕ):ℕ:=enc (W.map fun w=>w.getD i false)
theorem qG (W:L0 (L0 B0)) (i r:ℕ):
   (W.map fun w=>w.getD i false).getD r false=(W.getD r []).getD i false:=by
 simp only [jh,List.getElem?_map]; cases W[r]?<;>simp
theorem yu (W:L0 (L0 B0)) (i r:ℕ):
   (beh W i).testBit r=(W.getD r []).getD i false:=by
 rw [beh,zq,qG]
theorem zY {W:L0 (L0 B0)} {r:ℕ} (h:r < W.length):W.getD r []∈W:=by
 simp only [jh,jJ h,Option.getD_some]
 exact ju h
theorem zX {W:L0 (L0 B0)} {r:ℕ} (h:W.length<=r):W.getD r []=[]:=by
 simp [jh,List.getElem?_eq_none h]
theorem qI {w:L0 B0} {g:Gate} {i:ℕ} (hi:i≠w.length):
   (step w g).getD i false=w.getD i false:=by
 simp only [step,jh]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 · rw [List.getElem?_append_left h]
 · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
theorem qH {w:L0 B0} {g:Gate}:
   (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,jh]
theorem qy (W:L0 (L0 B0)) (g:Gate) (r:ℕ):
   (W.map (fun w=>step w g)).getD r []=if r < W.length then step (W.getD r []) g else []:=by
 simp only [jh,List.getElem?_map]
 by_cases h:r < W.length
 · simp [h]
 · simp [h]
theorem qE {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L) (g:Gate) {i:ℕ}
   (hi:i≠L):beh (W.map (fun w=>step w g)) i=beh W i:=by
 apply X; intro r
 rw [yu,yu,qy]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]; rw [qI (by rw [hl _ (zY h)]; exact hi)]
 · simp only [h,↓reduceIte]; rw [zX (xx h)]
theorem beh_beyond {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L) {i:ℕ}
   (hi:L<=i):beh W i=0:=by
 apply X; intro r
 rw [yu,Nat.zero_testBit]
 by_cases h:r < W.length
 · exact List.getD_eq_default _ _ (by rw [hl _ (zY h)]; exact hi)
 · rw [zX (xx h)]; rfl
theorem ac {NM:ℕ} {W:L0 (L0 B0)} (hN:W.length=NM) (i r:ℕ) (hr:NM<=r):
   (beh W i).testBit r=false:=by
 rw [yu,zX (by omega)]; rfl
lemma qC {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x&&&xP=x:=by
 apply X; intro r
 rw [jy,hCELL,ji]
 by_cases h:r < NM<;>simp [h]; exact hx r (xx h)
lemma qK {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x|||xP=xP:=by
 apply X; intro r
 rw [jz,hCELL,ji]
 by_cases h:r < NM<;>simp [h]; exact hx r (xx h)
def okGateN (g:Gate):Prop:=
 g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length<=2
theorem vk {NM:ℕ} {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L)
   (hN:W.length=NM) (g:Gate) (z:ℕ)
   (hz:∀ r,(r < NM->z.testBit r=
       g.op.eval (g.inputs.map fun i=>(W.getD r []).getD i false))∧
     (NM<=r->z.testBit r=false)):
   beh (W.map (fun w=>step w g)) L=z:=by
 apply X; intro r
 rw [yu,qy]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]
   have:=qH (w:=W.getD r []) (g:=g)
   rw [hl _ (zY h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem qQ {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L)
   (hN:W.length=NM) (av:F0 ℕ) (yw:∀ i,inAvailM xP av (beh W i))
   (g:Gate) (hg:okGateN g):
   ∃ z,(inAvailM xP av z∨(∃ a∈av,∃ b∈av,a≠b∧z∈yl xP a b)∨
       (g.op=GateOp.not∧∃ a∈av,z∈yR xP a))∧
     beh (W.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=ac hN
 have hmk:∀ r,NM<=r->xP.testBit r=false:=fun r hr=>by
   rw [hCELL,ji]; simp; omega
 have hmk':∀ r,r < NM->xP.testBit r=true:=fun r hr=>by
   rw [hCELL,ji]; simp; omega
 match inputs,hlen with
 | [],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨xP,V (G (V rfl)),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
   · refine ⟨0,V (V rfl),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
   · refine ⟨xP,V (G (V rfl)),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i,V (yw i),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],hi i r⟩
   · refine ⟨beh W i,V (yw i),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],hi i r⟩
   · refine ⟨xP^^^beh W i,?_,vk hl hN _ _ ?_⟩
     · rcases yw i with h0 | h1 | hmem
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:xP^^^beh W i=0
         · exact V (V hz0)
         · by_cases hz1:xP^^^beh W i=xP
           · exact V (G (V hz1))
           · exact G (G ⟨rfl,beh W i,hmem,Y.mpr ⟨jO _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr=>by simp [jf,hmk' r hr,yu,GateOp.eval],
         fun hr=>by simp [jf,hmk r hr,hi i r hr]⟩
 | [i,j],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i&&&beh W j,?_,vk hl hN _ _ ?_⟩
     · by_cases hz0:beh W i&&&beh W j=0
       · exact V (V hz0)
       · by_cases hz1:beh W i&&&beh W j=xP
         · exact V (G (V hz1))
         · rcases yw i with hi0 | hi1 | him
           · simp [hi0] at hz0
           · left; rw [hi1,jr,qC hCELL (hi j)]; exact yw j
           · rcases yw j with hj0 | hj1 | hjm
             · simp [hj0] at hz0
             · left; rw [hj1,qC hCELL (hi i)]; exact yw i
             · by_cases he:beh W i=beh W j
               · left; rw [he,jB]; exact yw j
               · exact G (V ⟨_,him,_,hjm,he,Y.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
   · refine ⟨beh W i|||beh W j,?_,vk hl hN _ _ ?_⟩
     · by_cases hz0:beh W i|||beh W j=0
       · exact V (V hz0)
       · by_cases hz1:beh W i|||beh W j=xP
         · exact V (G (V hz1))
         · rcases yw i with hi0 | hi1 | him
           · left; rw [hi0,xF]; exact yw j
           · rw [hi1,jn,qK hCELL (hi j)] at hz1; exact absurd rfl hz1
           · rcases yw j with hj0 | hj1 | hjm
             · left; rw [hj0,xp]; exact yw i
             · rw [hj1,qK hCELL (hi i)] at hz1; exact absurd rfl hz1
             · by_cases he:beh W i=beh W j
               · left; rw [he,Nat.or_self]; exact yw j
               · exact G (V ⟨_,him,_,hjm,he,Y.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
   · refine ⟨xP^^^beh W i,?_,vk hl hN _ _ ?_⟩
     · rcases yw i with h0 | h1 | hmem
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:xP^^^beh W i=0
         · exact V (V hz0)
         · by_cases hz1:xP^^^beh W i=xP
           · exact V (G (V hz1))
           · exact G (G ⟨rfl,beh W i,hmem,Y.mpr ⟨jO _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr=>by simp [jf,hmk' r hr,yu,GateOp.eval],
         fun hr=>by simp [jf,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def stepAll (gs:L0 Gate) (W:L0 (L0 B0)):L0 (L0 B0):=
 gs.foldl (fun W g=>W.map (fun w=>step w g)) W
theorem stepAll_eq (gs:L0 Gate):
   ∀ W,stepAll gs W=W.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro W; simp [stepAll]
 | cons g gs ih=>intro W; show stepAll gs (W.map (fun w=>step w g))=_; rw [ih,List.map_map]; rfl
theorem to_buildM1 {NM xP xM:ℕ} (hCELL:xP=2^NM - 1)
   (gs:L0 Gate) (hg:∀ g∈gs,okGateN g)
   (ht0:xM≠0) (ht1:xM≠xP):
   ∀ (L:ℕ) (W:L0 (L0 B0)) (av:F0 ℕ),(∀ w∈W,w.length=L)->W.length=NM->
     (∀ i,inAvailM xP av (beh W i))->∀ o,beh (stepAll gs W) o=xM->
     yi (yl xP) (yR xP) xM gs.length (notCountG gs) av:=by
 induction gs with
 | nil=>
   intro L W av _ _ yw o ho
   rcases (ho ▸ yw o) with h0 | h1 | hmem
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hmem
 | cons g gs ih=>
   intro L W av hl hN yw o ho
   obtain ⟨z,hz,hbz⟩:=qQ hCELL hl hN av yw g (hg g (by simp))
   have hl':∀ w∈W.map (fun w=>step w g),w.length=L+1:=by
     intro w hw; obtain ⟨w0,hw0,rfl⟩:=jA.mp hw; simp [step,hl w0 hw0]
   have hN':(W.map (fun w=>step w g)).length=NM:=by simp [hN]
   rw [ja,qp]
   rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
   · have hinv':∀ i,inAvailM xP av (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact hin
       · rw [qE hl g hi]; exact yw i
     exact V (buildT_mono_t (ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ av hl' hN' hinv' o ho) (Nat.le_add_left _ _))
   · have hinv':∀ i,inAvailM xP (insert z av) (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact G (G (jl _ _))
       · rw [qE hl g hi]
         rcases yw i with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
     exact G (V ⟨a,ha,b,hb,hab,z,hz,
       buildT_mono_t (ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) (Nat.le_add_left _ _)⟩)
   · have hinv':∀ i,inAvailM xP (insert z av) (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact G (G (jl _ _))
       · rw [qE hl g hi]
         rcases yw i with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
     simp only [hnot,qe,Bool.toNat_true]
     exact G (G ⟨by omega,a,ha,z,hz,
       by simpa only [Nat.add_sub_cancel_left] using ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
theorem to_buildM {NM xP xM:ℕ} (hCELL:xP=2^NM - 1)
   (gs:L0 Gate) (hg:∀ g∈gs,okGateN g)
   (ht0:xM≠0) (ht1:xM≠xP):
   ∀ (L:ℕ) (W:L0 (L0 B0)) (av:F0 ℕ),(∀ w∈W,w.length=L)->W.length=NM->
     (∀ i,inAvailM xP av (beh W i))->∀ o,beh (stepAll gs W) o=xM->
     yi (yl xP) (yR xP) xM gs.length gs.length av:=
 fun L W av hl hN yw o ho=>
   buildT_mono_t (to_buildM1 hCELL gs hg ht0 ht1 L W av hl hN yw o ho) (zl gs)
end CircBridge
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 4808238260
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def X_FULL : List (List Bool) := allCells.map (fun p => PEqualNP.Represents.oneEach p.1 p.2)
lemma hCELL : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i => let x := beh X_FULL i; Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (4808238260 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
abbrev SubR := SubRefute TARGET_FULL (avMOf INP_ALL)
abbrev mkIw := mkInpw NM INP_ALL
abbrev chkN := checkNode NM CELL_FULL TARGET_FULL INP_ALL
abbrev pSub := @prove_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev eSub := @empty_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev fnN (u : Bool) (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF u M t ng m60 g k s.ls s.nt s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, true, Nat.sub bi (sumC l), l⟩)
section Checks
def rootSelection (bits : ℕ) : List W → List W
 | [] => []
 | w :: ws => bif bits.testBit 0 then w :: rootSelection (bits / 2) ws
     else rootSelection (bits / 2) ws
def cachedRoots (ws : List W) (budget : ℕ) (masks : List ℕ) : List St :=
 masks.map fun m => let wires := rootSelection m ws; ⟨0, true, budget - sumC wires, wires⟩
theorem rootChecked {l r : List St} {f : St → Bool} (h : l = r)
 (q : l.all f = true) : r.all f = true := h ▸ q
abbrev Q (l : List St) (f : St → Bool) := l.all f = true
abbrev T (l : List St) (n : ℕ) := l.take n
abbrev D (l : List St) (n : ℕ) := l.drop n
abbrev S (l : List St) (o n : ℕ) := T (D l o) n
abbrev E (l : List St) (u : Bool) (m x g k : ℕ) := l.flatMap (kidsL u m x g k)
theorem qa {l : List St} {f : St → Bool} (n : ℕ) (a : Q (T l n) f) (b : Q (D l n) f) : Q l f := all_first l f n a b
theorem qb {l : List St} {f : St → Bool} (o n : ℕ) (a : Q (S l o n) f) (b : Q (D l (o + n)) f) : Q (D l o) f := all_next l f o n a b
def pn_0 : ℕ := (Nat.lor (Nat.shiftLeft 0x1 60) 0x10101010101010)
def pn_1 : ℕ := (Nat.lor (Nat.shiftLeft 0x1 60) 0xefefef10101010)
def pn_2 : ℕ := (Nat.lor (Nat.shiftLeft 0xf 60) 0xf00000000000000)
def pn_3 : ℕ := (Nat.lor (Nat.shiftLeft 0xe 60) 0xe0e0e0e0e0e0e0)
def pn_4 : ℕ := (Nat.lor (Nat.shiftLeft 0x1 60) 0xf00000000000000)
def pn_5 : ℕ := (Nat.lor (Nat.shiftLeft 0x1 60) 0xfe0e0e0e0e0e0e0)
def pn_6 : ℕ := (Nat.lor (Nat.shiftLeft 0xf 60) 0xf0000ff000000ff)
def pn_7 : ℕ := (Nat.lor (Nat.shiftLeft 0xf 60) 0xd0000fd000000fd)
def pn_8 : ℕ := (Nat.lor (Nat.shiftLeft 0xf 60) 0xd0202fd020202fd)
def pn_9 : ℕ := (Nat.lor (Nat.shiftLeft 0x2 60) 0x525252525252525)
def pn_10 : ℕ := (Nat.lor (Nat.shiftLeft 0x2 60) 0x525da2525252525)
def pn_11 : ℕ := (Nat.lor (Nat.shiftLeft 0x4 60) 0x40404040404040)
def pn_12 : ℕ := (Nat.lor (Nat.shiftLeft 0x4 60) 0xbf4040bf40bf40)
def pn_13 : ℕ := (Nat.lor (Nat.shiftLeft 0x9 60) 0x898989898989898)
def pn_14 : ℕ := (Nat.lor (Nat.shiftLeft 0x9 60) 0x898989898679898)
def pn_15 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x38007 60) 0xe001c0038007) 60) 0xe001c0038007)
def pn_16 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x38007 60) 0xe001c0038007) 60) 0xe001fffc7ff8)
def pn_17 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0038 60) 0x7000e001c0038) 60) 0x7000e001c0038)
def pn_18 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0038 60) 0x7000e001c0038) 60) 0xff8fff1c01c0038)
def pn_19 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0x0)
def pn_20 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200040 60) 0x8001000200040) 60) 0x8001000200040)
def pn_21 : ℕ := (Nat.lor (Nat.shiftLeft 0xff7ffefffdfffbf 60) 0x0)
def pn_22 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200040 60) 0xff7ffefffdfffbf) 60) 0x8001000200040)
def pn_23 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0x0) 60) 0x0)
def pn_24 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c00380 60) 0x7000e001c00380) 60) 0x7000e001c00380)
def pn_25 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e3ffc7f 60) 0x0) 60) 0x0)
def pn_26 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e3ffc7f 60) 0x7000e001c00380) 60) 0x7000e001c00380)
def pn_27 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e007c00 60) 0xf801f003e007c00) 60) 0xf801f003e007c00)
def pn_28 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x0) 60) 0x0)
def pn_29 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2248449 60) 0x89211242248449) 60) 0x89211242248449)
def pn_30 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7bb6 60) 0x0) 60) 0x0)
def pn_31 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x224fbb6 60) 0x89211242248449) 60) 0x89211242248449)
def pn_32 : ℕ := (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x1fffc0000000)
def pn_33 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4410882 60) 0x110422084410882) 60) 0x110422084410882)
def pn_34 : ℕ := (Nat.lor (Nat.shiftLeft 0x777d 60) 0x1ddf40000000)
def pn_35 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4410882 60) 0x11042208441777d) 60) 0x1105ddf44410882)
def pn_36 : ℕ := (Nat.lor (Nat.shiftLeft 0x3fff8000 60) 0x0)
def pn_37 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88a1114 60) 0x2228445088a1114) 60) 0x2228445088a1114)
def pn_38 : ℕ := (Nat.lor (Nat.shiftLeft 0x37758000 60) 0x0)
def pn_39 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88a1114 60) 0x222844537759114) 60) 0x2228445088a1114)
def pn_40 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fffc0000000 60) 0xfffe00000007fff)
def pn_41 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11002200 60) 0x440088011002200) 60) 0x440088011002200)
def pn_42 : ℕ := (Nat.lor (Nat.shiftLeft 0x177fc0000000 60) 0xbbfe00000005dff)
def pn_43 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11002200 60) 0x440177fd1002200) 60) 0xbbfe88011005dff)
def pn_44 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fff8000 60) 0xfffe00000000000) 60) 0x3fff8000)
def pn_45 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20104020 60) 0x804100820104020) 60) 0x804100820104020)
def pn_46 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fef8000 60) 0x7fbe00000000000) 60) 0x1fef8000)
def pn_47 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fefc020 60) 0x7fbf00820104020) 60) 0x80410081fefc020)
def pn_48 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1800c00 60) 0x6003001800c0060) 60) 0x3001800c006003)
def pn_49 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1800c00 60) 0x6003001800c0060) 60) 0x3001fff3ff9ffc)
def pn_50 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00f007 60) 0x803c01e00f00780) 60) 0x3c01e00f007803c)
def pn_51 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00f007 60) 0x803c01e00f00780) 60) 0x3cfe180f007803c)
def pn_52 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffffffff 60) 0xff0000000000000)
def pn_53 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20010008 60) 0x4002001000800) 60) 0x400200100080040)
def pn_54 : ℕ := (Nat.lor (Nat.shiftLeft 0xfdffefff7ff 60) 0xbf0000000000000)
def pn_55 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20010008 60) 0x40fdffefff7ff) 60) 0xbf0200100080040)
def pn_56 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff 60) 0xffff00000000000) 60) 0x0)
def pn_57 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0060030 60) 0x1800c006003001) 60) 0x800c00600300180)
def pn_58 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x79ffcf 60) 0xfe7f00000000000) 60) 0x0)
def pn_59 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc079ffcf 60) 0xfe7f0c006003001) 60) 0x800c00600300180)
def pn_60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff800000 60) 0x0) 60) 0x0)
def pn_61 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf007803c0 60) 0x1e00f007803c01e) 60) 0xf007803c01e00)
def pn_62 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff800000 60) 0x0) 60) 0x0)
def pn_63 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff803c0 60) 0x1e00f007803c01e) 60) 0xf007803c01e00)
def pn_64 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fff00000000000 60) 0x0)
def pn_65 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x122891448 60) 0xa245122891448a2) 60) 0x45122891448a245)
def pn_66 : ℕ := (Nat.lor (Nat.shiftLeft 0x1dba00000000000 60) 0x0)
def pn_67 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x122891448 60) 0xbdba122891448a2) 60) 0x45122891448a245)
def pn_68 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff8003ff 60) 0xe0000000000001f) 60) 0xff0000000001fff)
def pn_69 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4002001 60) 0x800400200100) 60) 0x80040020010008)
def pn_70 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffb8003fe 60) 0xe0000000000001f) 60) 0xf70000000001ff7)
def pn_71 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffb8023fe 60) 0xe0080040020011f) 60) 0xf70040020011ff7)
def pn_72 : ℕ := (Nat.lor (Nat.shiftLeft 0x3ffe0 60) 0x0)
def pn_73 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x249124892 60) 0x449224912489244) 60) 0x922491248924492)
def pn_74 : ℕ := (Nat.lor (Nat.shiftLeft 0x36da0 60) 0x0)
def pn_75 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x249124892 60) 0x4492249124b6da4) 60) 0x922491248924492)
def pn_76 : ℕ := (Nat.lor (Nat.shiftLeft 0x7ffc0000 60) 0xfff8003ffe000)
def pn_77 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x480240120 60) 0x90048024012009) 60) 0x4802401200900)
def pn_78 : ℕ := (Nat.lor (Nat.shiftLeft 0x5bfc0000 60) 0xb7f8002dfe000)
def pn_79 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x480240120 60) 0x9004805bfd2009) 60) 0xb7fa402dfe900)
def pn_80 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffc00 60) 0xfff80000000) 60) 0x7ffc000000)
def pn_81 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x810408204 60) 0x102081040820410) 60) 0x208104082041020)
def pn_82 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f7c00 60) 0x7ef80000000) 60) 0x3f7c000000)
def pn_83 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8103f7e04 60) 0x10207efc0820410) 60) 0x208103f7e041020)
def pn_84 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7803c01 60) 0xe00f007803c01e0) 60) 0xf007803c01e00f)
def pn_85 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7803c01 60) 0xe00f007803c01e0) 60) 0xf007803c01fff0)
def pn_86 : ℕ := (Nat.lor (Nat.shiftLeft 0x1f 60) 0xfffffffffffe000)
def pn_87 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8004002 60) 0x1000800400200) 60) 0x100080040020010)
def pn_88 : ℕ := (Nat.lor (Nat.shiftLeft 0x1f 60) 0xefff7ffbffde000)
def pn_89 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8004002 60) 0x100080040021f) 60) 0xefff7ffbffde010)
def pn_90 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffffffe0 60) 0x0)
def pn_91 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3001800c 60) 0x6003001800c00) 60) 0x6003001800c0060)
def pn_92 : ℕ := (Nat.lor (Nat.shiftLeft 0xfcffe7ff3e0 60) 0x0)
def pn_93 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3001800c 60) 0x60fcffe7ff3e0) 60) 0x6003001800c0060)
def pn_94 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1488a4452 60) 0x22911488a445222) 60) 0x911488a44522291)
def pn_95 : ℕ := (Nat.lor (Nat.shiftLeft 0x3adc0 60) 0x0)
def pn_96 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1488a4452 60) 0x22911488a47adc2) 60) 0x911488a44522291)
def pn_97 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fff00000000000 60) 0x3ffffff)
def pn_98 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210108084 60) 0x42021010808404) 60) 0x202101080840420)
def pn_99 : ℕ := (Nat.lor (Nat.shiftLeft 0x1bdf00000000000 60) 0x37bfbdf)
def pn_100 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x210108084 60) 0x1bdf21010808404) 60) 0x2021010837bfbdf)
def pn_101 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff8003ff 60) 0xe0000007ffc0000) 60) 0x7ffc000000)
def pn_102 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000800 60) 0x400200100080040) 60) 0x20010008004002)
def pn_103 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffe8003ff 60) 0xa0000007ff40000) 60) 0x7ff4000000)
def pn_104 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffe800bff 60) 0xa0020017ff40040) 60) 0x20017ff4004002)
def pn_105 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffc00 60) 0x0) 60) 0xfff8000000000)
def pn_106 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422211108 60) 0x884442221110888) 60) 0x444222111088844)
def pn_107 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5eec00 60) 0x0) 60) 0xbdd8000000000)
def pn_108 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4225eed08 60) 0x884442221110888) 60) 0x44bdda111088844)
def pn_109 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff8000001f 60) 0xff0000000000000)
def pn_110 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x884442221 60) 0x110888444222111) 60) 0x88844422211108)
def pn_111 : ℕ := (Nat.lor (Nat.shiftLeft 0x77b8000000e 60) 0xf70000000000000)
def pn_112 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x884442221 60) 0x110877bc422210e) 60) 0xf78844422211108)
def pn_113 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0 60) 0x70001c0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x70001c0007000) 60) 0x1c00070001c0007)
def pn_114 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0 60) 0x70001c0007000) 60) 0x1c00070001c0007) 60) 0x1c00070001c0) 60) 0x70001c0007000) 60) 0x1ffff8fffe3fff8)
def pn_115 : ℕ := (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0xfc0000000000000)
def pn_116 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00 60) 0x78001e00078001) 60) 0xe00078001e00078) 60) 0x1e00078001e00) 60) 0x78001e00078001) 60) 0xe00078001e00078)
def pn_117 : ℕ := (Nat.lor (Nat.shiftLeft 0x3ff87ffe 60) 0x1c0000000000000)
def pn_118 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00 60) 0x78001e00078001) 60) 0xe00078001e00078) 60) 0x1e00078001e00) 60) 0x78001e3ff87ffe) 60) 0x1c0078001e00078)
def pn_119 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0xfffffffc0000000) 60) 0x0)
def pn_120 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x80002000080002) 60) 0x80002000080) 60) 0x2000080002000) 60) 0x80002000080002) 60) 0x80002000080)
def pn_121 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffdffff7fffdfff 60) 0xf7fffdfc0000000) 60) 0x0)
def pn_122 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 60) 0x80002000080002) 60) 0x80002000080) 60) 0xffdffff7fffdfff) 60) 0xf7fffdfc0080002) 60) 0x80002000080)
def pn_123 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffffffffff 60) 0x0) 60) 0x0) 60) 0x0)
def pn_124 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c000 60) 0x70001c00070001c) 60) 0x70001c000700) 60) 0x1c00070001c000) 60) 0x70001c00070001c) 60) 0x70001c000700)
def pn_125 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f8fffe3fff8ff 60) 0x0) 60) 0x0) 60) 0x0)
def pn_126 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c000 60) 0x70001c00070001c) 60) 0x3f8fffe3fff8ff) 60) 0x1c00070001c000) 60) 0x70001c00070001c) 60) 0x70001c000700)
def pn_127 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xfffffffffffffff) 60) 0xfc0000000000000) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_128 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60001 60) 0x800060001800060) 60) 0x1800060001800) 60) 0x60001800060001) 60) 0x800060001800060) 60) 0x1800060001800)
def pn_129 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e 60) 0x7fff9fffe7fff9f) 60) 0xfc0000000000000) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_130 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6003e 60) 0x7fff9fffe7fff9f) 60) 0xfc1800060001800) 60) 0x60001800060001) 60) 0x800060001800060) 60) 0x1800060001800)
def pn_131 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffc0 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_132 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf8003e 60) 0xf8003e000f80) 60) 0x3e000f8003e000) 60) 0xf8003e000f8003e) 60) 0xf8003e000f80) 60) 0x3e000f8003e000)
def pn_133 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffc0 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_134 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffe 60) 0xf8003e000f80) 60) 0x3e000f8003e000) 60) 0xf8003e000f8003e) 60) 0xf8003e000f80) 60) 0x3e000f8003e000)
def pn_135 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffff 60) 0x0) 60) 0x0) 60) 0x0)
def pn_136 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa2242 60) 0x8890a22428890a2) 60) 0x2428890a2242889) 60) 0xa22428890a2242) 60) 0x8890a22428890a2) 60) 0x2428890a2242889)
def pn_137 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3d776 60) 0x0) 60) 0x0) 60) 0x0)
def pn_138 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa2242 60) 0x8890a22428890a2) 60) 0x2428890a227d776) 60) 0xa22428890a2242) 60) 0x8890a22428890a2) 60) 0x2428890a2242889)
def pn_139 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfc0000000000000) 60) 0x0) 60) 0xffffc0000fff) 60) 0xfc0000000000000)
def pn_140 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x104084 60) 0x102104084102104) 60) 0x84102104084102) 60) 0x104084102104084) 60) 0x102104084102104) 60) 0x84102104084102)
def pn_141 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefb 60) 0xf40000000000000) 60) 0x0) 60) 0xefbf40000efb) 60) 0xf40000000000000)
def pn_142 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x104084 60) 0x102104084102efb) 60) 0xf44102104084102) 60) 0x104084102104084) 60) 0x102efbf44102efb) 60) 0xf44102104084102)
def pn_143 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffc0 60) 0x3ffff000) 60) 0xffffc0000) 60) 0x3f) 60) 0xfff000000000000) 60) 0x3ffff)
def pn_144 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 60) 0x10000400010000) 60) 0x400010000400010) 60) 0x400010000400) 60) 0x10000400010000) 60) 0x400010000400010)
def pn_145 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffbc0 60) 0x3ffef000) 60) 0xfffbc0000) 60) 0x3f) 60) 0xfef000000000000) 60) 0x3ffef)
def pn_146 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffbc0 60) 0x1000043ffef000) 60) 0x400010fffbc0010) 60) 0x40001000043f) 60) 0xfef000400010000) 60) 0x40001000043ffef)
def pn_147 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffc0000000 60) 0x0) 60) 0xffffc0) 60) 0x0) 60) 0x0)
def pn_148 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x208908 60) 0x224208908224208) 60) 0x908224208908224) 60) 0x208908224208908) 60) 0x224208908224208) 60) 0x908224208908224)
def pn_149 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdf76c0000000 60) 0x0) 60) 0xdf76c0) 60) 0x0) 60) 0x0)
def pn_150 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x208908 60) 0x224df76c8224208) 60) 0x908224208908224) 60) 0x208908224df76c8) 60) 0x224208908224208) 60) 0x908224208908224)
def pn_151 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xfff000000000000) 60) 0x0) 60) 0x3ffff000000) 60) 0x3ffff000) 60) 0xffffc0000)
def pn_152 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x410010 60) 0x400410010400410) 60) 0x10400410010400) 60) 0x410010400410010) 60) 0x400410010400410) 60) 0x10400410010400)
def pn_153 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2f 60) 0xbff000000000000) 60) 0x0) 60) 0x2fbff000000) 60) 0x2fbff000) 60) 0xbeffc0000)
def pn_154 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41002f 60) 0xbff410010400410) 60) 0x10400410010400) 60) 0x41002fbff410010) 60) 0x40041002fbff410) 60) 0x10400beffd0400)
def pn_155 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffff000000000 60) 0xffffc0000000000) 60) 0x0) 60) 0x3ffff000000000)
def pn_156 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x841021 60) 0x40841021040841) 60) 0x21040841021040) 60) 0x841021040841021) 60) 0x40841021040841) 60) 0x21040841021040)
def pn_157 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1efbf000000000 60) 0x7befc0000000000) 60) 0x0) 60) 0x1efbf000000000)
def pn_158 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x841021 60) 0x40841021040841) 60) 0x1efbf841021040) 60) 0x7befe1040841021) 60) 0x40841021040841) 60) 0x1efbf841021040)
def m0 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w0 : List W := mkIw 1835463 1310852 []
abbrev f0 := fnN true 1835463 1310852 524611 m0 0
abbrev r0 := rsN m0 0 0 5 w0
lemma c0 : chkN 1835463 1310852 524611 m0 0 0 5 [] w0 = true := by decide +kernel
lemma q1: Q r0 (f0 5) := by decide +kernel
lemma s0 : SubR 1835463 5 := pSub c0 ball_nil q1
lemma s1 : SubR 4981971 5 :=
  permSubRefuteBy [(8,22),(8,20),(8,10),(7,18),(6,19),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
def m2 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w2 : List W := mkIw 5506389 1311764 []
abbrev f2 := fnN true 5506389 1311764 4194625 m2 0
abbrev r2 := rsN m2 0 0 5 w2
lemma c2 : chkN 5506389 1311764 4194625 m2 0 0 5 [] w2 = true := by decide +kernel
lemma q2: Q r2 (f2 5) := by decide +kernel
lemma s2 : SubR 5506389 5 := pSub c2 ball_nil q2
lemma s3 : SubR 5768598 5 :=
  permSubRefuteBy [(6,19),(10,20),(8,22),(6,18),(6,7),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s4 : SubR 9177315 5 :=
  permSubRefuteBy [(20,23),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s5 : SubR 12848241 5 :=
  permSubRefuteBy [(20,23),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s6 : SubR 13110450 5 :=
  permSubRefuteBy [(10,23),(6,19),(8,22),(10,20),(8,11),(6,18),(6,7),(2,4),(2,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s7 : SubR 5058579 5 :=
  permSubRefuteBy [(8,22),(8,20),(7,18),(6,19),(8,16),(7,13),(6,12),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s8 : SubR 6656025 5 :=
  permSubRefuteBy [(8,22),(6,21),(8,20),(7,18),(6,19),(8,16),(7,15),(6,12),(2,4),(0,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s9 : SubR 1864128 5 :=
  permSubRefuteBy [(19,22),(0,2),(0,14),(0,10),(4,13),(2,12),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s10 : SubR 2929344 5 :=
  permSubRefuteBy [(6,21),(6,8),(7,8),(8,18),(7,20),(6,19),(8,15),(2,7),(1,6),(2,13),(1,12),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s11 : SubR 5592384 5 :=
  permSubRefuteBy [(4,16),(2,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s12 : SubR 6657600 5 :=
  permSubRefuteBy [(8,22),(6,21),(8,20),(7,18),(6,19),(2,6),(8,16),(7,15),(1,6),(2,12),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s13 : SubR 637536678 5 :=
  permSubRefuteBy [(0,29),(2,26),(4,25),(6,11),(6,10),(6,7),(4,18),(4,5),(2,20),(0,22),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s14 : SubR 704645802 5 :=
  permSubRefuteBy [(18,19),(18,20),(20,29),(19,27),(18,25),(1,11),(0,9),(2,7),(0,6),(2,5),(1,8),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s15 : SubR 596377635 5 :=
  permSubRefuteBy [(7,8),(6,7),(6,20),(20,29),(8,25),(7,24),(6,23),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s16 : SubR 698613801 5 :=
  permSubRefuteBy [(7,8),(6,8),(7,20),(6,19),(20,29),(19,27),(8,24),(7,23),(6,21),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s17 : SubR 851968050 5 :=
  permSubRefuteBy [(20,22),(18,22),(10,22),(8,22),(20,29),(18,28),(10,25),(8,23),(6,19),(2,4),(2,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s18 : SubR 119275968 5 :=
  permSubRefuteBy [(0,4),(2,26),(2,22),(0,25),(0,10),(4,24),(2,19),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s19 : SubR 187433664 5 :=
  permSubRefuteBy [(18,20),(18,19),(20,27),(8,19),(7,18),(8,25),(2,7),(1,6),(2,24),(1,21),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s20 : SubR 425985600 5 :=
  permSubRefuteBy [(18,19),(8,18),(20,28),(19,27),(7,18),(2,6),(8,24),(7,22),(1,6),(2,21),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s21 : SubR 647498112 5 :=
  permSubRefuteBy [(0,4),(2,18),(4,29),(4,22),(18,26),(2,6),(0,25),(0,10),(6,23),(4,19),(2,11),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s22 : SubR 715655808 5 :=
  permSubRefuteBy [(19,20),(6,7),(20,29),(8,19),(18,27),(8,25),(2,7),(6,23),(2,21),(1,11),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s23 : SubR 886050048 5 :=
  permSubRefuteBy [(0,4),(2,4),(2,18),(18,29),(0,6),(6,28),(4,26),(2,23),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s24 : SubR 954207744 5 :=
  permSubRefuteBy [(19,20),(7,8),(20,29),(19,28),(18,27),(1,2),(8,23),(7,22),(6,21),(2,11),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s25 : SubR 23622321558 5 :=
  permSubRefuteBy [(8,34),(10,32),(6,31),(10,20),(8,22),(6,18),(6,7),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma s26 : SubR 40802191782 5 :=
  permSubRefuteBy [(0,2),(0,1),(2,35),(1,32),(0,31),(6,11),(0,18),(2,20),(1,19),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s27 : SubR 7518028224 5 :=
  permSubRefuteBy [(2,32),(1,31),(0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s28 : SubR 22554084672 5 :=
  permSubRefuteBy [(0,2),(1,19),(19,34),(0,7),(7,32),(2,30),(1,22),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s29 : SubR 40812153216 5 :=
  permSubRefuteBy [(0,2),(1,2),(1,18),(18,35),(0,6),(6,32),(2,31),(1,23),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s30 : SubR 55848209664 5 :=
  permSubRefuteBy [(0,2),(1,18),(2,19),(19,35),(18,34),(1,6),(0,7),(7,32),(6,23),(2,22),(1,11),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
def l31 : List (ℕ × ℕ) := [(5506389,6),(5768598,6),(1835463,6),(4981971,6)]
def g31 : ℕ := 0x820820
def b31 : ℕ := 0x861861
def m31 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w31 : List W := mkIw 6030807 1311892 l31
abbrev f31 := fnN true 6030807 1311892 4718915 m31 g31
abbrev r31 := rsN m31 g31 b31 7 w31
lemma c31 : chkN 6030807 1311892 4718915 m31 g31 b31 7 l31 w31 = true := by decide +kernel
lemma q3: Q r31 (f31 7) := by decide +kernel
lemma s31 : SubR 6030807 7 := pSub c31 (ball_cons s2 (ball_cons s3 (ball_cons s0 (ball_cons s1 ball_nil)))) q3
def l32 : List (ℕ × ℕ) := [(5506389,6)]
def g32 : ℕ := 0x20
def b32 : ℕ := 0x20
def m32 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w32 : List W := mkIw 7604061 1311764 l32
abbrev f32 := fnN true 7604061 1311764 6292297 m32 g32
abbrev r32 := rsN m32 g32 b32 6 w32
lemma c32 : chkN 7604061 1311764 6292297 m32 g32 b32 6 l32 w32 = true := by decide +kernel
lemma q4: Q r32 (f32 6) := by decide +kernel
lemma s32 : SubR 7604061 6 := pSub c32 (ball_cons s2 ball_nil) q4
lemma s33 : SubR 7866270 6 :=
  permSubRefuteBy [(6,19),(10,20),(9,21),(8,22),(6,18),(6,7),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s34 : SubR 13372659 7 :=
  permSubRefuteBy [(20,23),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s31
def l35 : List (ℕ × ℕ) := [(5768598,6),(13110450,6)]
def g35 : ℕ := 0x820
def b35 : ℕ := 0x820
def m35 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w35 : List W := mkIw 14159286 9438388 l35
abbrev f35 := fnN true 14159286 9438388 4720898 m35 g35
abbrev r35 := rsN m35 g35 b35 6 w35
lemma c35 : chkN 14159286 9438388 4720898 m35 g35 b35 6 l35 w35 = true := by decide +kernel
lemma q5: Q r35 (f35 6) := by decide +kernel
lemma s35 : SubR 14159286 6 := pSub c35 (ball_cons s3 (ball_cons s6 ball_nil)) q5
lemma s36 : SubR 14945913 6 :=
  permSubRefuteBy [(20,23),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s37 : SubR 15208122 6 :=
  permSubRefuteBy [(10,23),(6,19),(8,22),(10,20),(9,21),(8,11),(6,18),(6,7),(2,4),(2,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
def l38 : List (ℕ × ℕ) := [(5058579,6)]
def g38 : ℕ := 0x20
def b38 : ℕ := 0x20
def m38 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w38 : List W := mkIw 6123543 1400852 l38
abbrev f38 := fnN true 6123543 1400852 4722691 m38 g38
abbrev r38 := rsN m38 g38 b38 6 w38
lemma c38 : chkN 6123543 1400852 4722691 m38 g38 b38 6 l38 w38 = true := by decide +kernel
lemma q6: Q r38 (f38 6) := by decide +kernel
lemma s38 : SubR 6123543 6 := pSub c38 (ball_cons s7 ball_nil) q6
lemma s39 : SubR 7720989 6 :=
  permSubRefuteBy [(19,21),(13,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s40 : SubR 15175737 6 :=
  permSubRefuteBy [(20,23),(19,21),(14,17),(13,15),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
def l41 : List (ℕ × ℕ) := [(1864128,6),(2929344,6)]
def g41 : ℕ := 0x820
def b41 : ℕ := 0x820
def m41 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w41 : List W := mkIw 3994560 1368192 l41
lemma s41 : SubR 3994560 6 :=
  eSub 3994560 1368192 2626368 m41 g41 b41 6 l41 w41 (by decide +kernel) (ball_cons s9 (ball_cons s10 ball_nil)) (by decide +kernel)
lemma s42 : SubR 6124992 6 :=
  permSubRefuteBy [(10,18),(8,11),(7,18),(5,11),(4,5),(2,4),(1,2),(11,16),(10,23),(8,22),(7,20),(1,19),(5,14),(4,13),(2,12),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
lemma s43 : SubR 7722816 6 :=
  permSubRefuteBy [(19,22),(13,16),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s44 : SubR 15179328 6 :=
  permSubRefuteBy [(20,23),(19,22),(14,17),(13,16),(8,11),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s45 : SubR 1864135 6 :=
  permSubRefuteBy [(1,2),(13,20),(8,12),(7,18),(2,15),(1,21),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
def l46 : List (ℕ × ℕ) := [(5768598,6)]
def g46 : ℕ := 0x20
def b46 : ℕ := 0x20
def m46 : ℕ := Nat.sub (Nat.shiftLeft 1 32) 1
def w46 : List W := mkIw 5858710 1139860 l46
abbrev f46 := fnN true 5858710 1139860 4718850 m46 g46
abbrev r46 := rsN m46 g46 b46 6 w46
lemma c46 : chkN 5858710 1139860 4718850 m46 g46 b46 6 l46 w46 = true := by decide +kernel
lemma q7: Q r46 (f46 6) := by decide +kernel
lemma s46 : SubR 5858710 6 := pSub c46 (ball_cons s3 ball_nil) q7
lemma s47 : SubR 13315250 6 :=
  permSubRefuteBy [(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s48 : SubR 654313959 6 :=
  permSubRefuteBy [(0,2),(2,4),(3,4),(3,29),(0,26),(2,25),(4,24),(6,11),(6,7),(7,10),(6,9),(4,18),(4,5),(1,3),(2,20),(1,22),(0,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s49 : SubR 771754926 6 :=
  permSubRefuteBy [(12,15),(14,15),(13,14),(13,29),(12,27),(15,26),(14,25),(11,15),(5,14),(3,13),(2,12),(6,11),(1,6),(5,18),(3,21),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s50 : SubR 905973174 6 :=
  permSubRefuteBy [(10,16),(22,29),(10,28),(4,26),(16,25),(4,11),(5,10),(11,19),(10,13),(5,20),(4,14),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s51 : SubR 973082298 6 :=
  permSubRefuteBy [(12,14),(13,14),(14,16),(13,29),(12,28),(16,27),(14,25),(11,16),(10,14),(9,13),(7,12),(0,11),(2,10),(1,9),(4,7),(2,18),(4,20),(0,19),(2,5),(1,22),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s52 : SubR 637692326 6 :=
  permSubRefuteBy [(1,29),(4,26),(2,25),(13,17),(13,16),(13,14),(2,19),(2,11),(1,22),(4,20),(4,7),(4,5),(2,10),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s53 : SubR 704817834 6 :=
  permSubRefuteBy [(4,16),(22,29),(16,27),(4,25),(16,17),(17,20),(15,16),(2,15),(4,11),(4,14),(11,19),(1,9),(4,13),(2,18),(4,7),(2,5),(1,12),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s54 : SubR 391905303 6 :=
  permSubRefuteBy [(16,28),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s55 : SubR 664535079 6 :=
  permSubRefuteBy [(18,20),(18,19),(16,19),(22,29),(14,20),(12,19),(13,18),(16,26),(14,25),(13,24),(12,23),(4,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
def l56 : List (ℕ × ℕ) := [(596377635,6),(698613801,6)]
def g56 : ℕ := 0x820
def b56 : ℕ := 0x820
def m56 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w56 : List W := mkIw 732692523 176422944 l56
abbrev f56 := fnN true 732692523 176422944 556269579 m56 g56
abbrev r56 := rsN m56 g56 b56 6 w56
lemma c56 : chkN 732692523 176422944 556269579 m56 g56 b56 6 l56 w56 = true := by decide +kernel
lemma q8: Q r56 (f56 6) := by decide +kernel
lemma s56 : SubR 732692523 6 := pSub c56 (ball_cons s15 (ball_cons s16 ball_nil)) q8
lemma s57 : SubR 766771245 6 :=
  permSubRefuteBy [(18,20),(19,20),(16,18),(22,29),(14,20),(19,27),(13,18),(16,26),(14,24),(13,23),(12,21),(4,5),(0,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s58 : SubR 869007411 7 :=
  permSubRefuteBy [(20,22),(18,22),(18,19),(10,19),(8,22),(20,29),(6,19),(7,18),(10,28),(8,25),(7,24),(6,23),(2,4),(2,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s31
lemma s59 : SubR 903086133 6 :=
  permSubRefuteBy [(1,13),(13,19),(2,7),(1,8),(8,14),(19,29),(8,20),(2,28),(14,26),(13,24),(7,23),(8,18),(5,7),(4,5),(4,10),(2,16),(0,1),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s60 : SubR 920125494 6 :=
  permSubRefuteBy [(2,8),(8,14),(8,20),(7,8),(13,20),(2,29),(14,28),(13,26),(7,25),(8,23),(5,7),(5,10),(2,16),(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s61 : SubR 971243577 7 :=
  permSubRefuteBy [(20,22),(19,22),(10,18),(8,22),(20,29),(19,28),(7,18),(10,27),(8,24),(7,23),(6,21),(2,4),(2,5),(0,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s31
lemma s62 : SubR 1022361660 6 :=
  permSubRefuteBy [(14,20),(8,19),(13,20),(19,29),(2,28),(14,27),(13,26),(7,23),(8,21),(5,7),(5,10),(1,22),(2,16),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s63 : SubR 255591360 6 :=
  permSubRefuteBy [(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s64 : SubR 732695232 6 :=
  permSubRefuteBy [(18,23),(19,21),(23,27),(21,24),(19,29),(18,25),(0,3),(0,5),(0,1),(5,11),(3,9),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56
lemma s65 : SubR 783813504 6 :=
  permSubRefuteBy [(12,18),(18,29),(15,27),(14,26),(13,25),(12,23),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s66 : SubR 920128896 6 :=
  permSubRefuteBy [(1,5),(1,4),(1,2),(7,10),(8,11),(11,19),(10,23),(8,22),(7,20),(5,29),(4,28),(2,26),(1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
lemma s67 : SubR 971247168 6 :=
  permSubRefuteBy [(18,23),(18,28),(19,21),(23,27),(19,29),(21,24),(19,22),(18,25),(3,5),(0,1),(5,11),(3,10),(1,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56
lemma s68 : SubR 1022365440 6 :=
  permSubRefuteBy [(13,18),(12,19),(19,29),(18,28),(15,27),(14,26),(13,23),(12,22),(6,7),(7,11),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s69 : SubR 119275975 6 :=
  permSubRefuteBy [(8,14),(8,26),(13,20),(13,25),(14,24),(2,13),(1,8),(8,12),(7,18),(2,15),(1,21),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s70 : SubR 374867350 6 :=
  permSubRefuteBy [(16,28),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s71 : SubR 596379875 6 :=
  permSubRefuteBy [(11,21),(21,27),(7,21),(11,29),(11,19),(7,25),(1,3),(5,18),(3,6),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56
lemma s72 : SubR 647498150 6 :=
  permSubRefuteBy [(4,10),(22,29),(11,19),(10,26),(5,20),(4,25),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
lemma s73 : SubR 715655850 6 :=
  permSubRefuteBy [(5,23),(23,27),(3,21),(11,24),(0,9),(0,18),(5,25),(1,3),(1,19),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56
lemma s74 : SubR 886050100 6 :=
  permSubRefuteBy [(1,7),(7,29),(2,28),(4,26),(1,23),(7,19),(10,20),(8,22),(7,11),(1,13),(4,14),(2,16),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s75 : SubR 954207800 6 :=
  permSubRefuteBy [(13,19),(7,18),(7,12),(6,13),(6,29),(19,28),(18,27),(12,23),(7,22),(11,13),(10,12),(11,21),(10,15),(5,6),(4,7),(3,6),(5,20),(4,14),(3,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s76 : SubR 664694784 6 :=
  permSubRefuteBy [(7,13),(2,7),(1,29),(2,14),(8,19),(2,20),(2,4),(14,26),(14,16),(10,13),(1,22),(10,25),(8,24),(7,23),(4,18),(2,17),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s77 : SubR 766955520 6 :=
  permSubRefuteBy [(7,13),(13,19),(1,29),(7,14),(19,27),(7,20),(14,26),(2,10),(14,16),(13,24),(1,22),(10,23),(8,21),(7,18),(4,17),(2,15),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s78 : SubR 903303168 6 :=
  permSubRefuteBy [(7,13),(1,19),(2,7),(1,8),(2,14),(19,29),(2,20),(2,4),(10,14),(14,16),(13,28),(1,22),(10,26),(8,24),(7,23),(4,18),(2,17),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s79 : SubR 852172850 6 :=
  permSubRefuteBy [(7,10),(8,20),(20,29),(7,14),(14,28),(10,25),(8,23),(7,17),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s80 : SubR 954433592 6 :=
  permSubRefuteBy [(7,8),(7,20),(10,19),(20,29),(19,28),(8,14),(7,13),(14,27),(13,23),(10,21),(8,17),(7,15),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s81 : SubR 647653760 6 :=
  permSubRefuteBy [(2,4),(4,7),(1,29),(7,10),(1,8),(2,13),(13,26),(13,16),(13,14),(1,19),(10,25),(8,22),(7,20),(4,23),(2,17),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s82 : SubR 715827840 6 :=
  permSubRefuteBy [(16,18),(22,29),(4,27),(4,12),(18,25),(12,20),(16,23),(2,4),(0,21),(0,14),(12,17),(2,19),(0,13),(4,15),(2,11),(1,9),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s83 : SubR 954437120 6 :=
  permSubRefuteBy [(4,16),(16,18),(12,22),(12,29),(4,28),(18,27),(12,20),(14,16),(2,4),(14,23),(0,21),(12,17),(2,19),(0,13),(0,1),(4,15),(2,11),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s84 : SubR 32212256670 6 :=
  permSubRefuteBy [(8,34),(9,33),(10,32),(6,31),(10,20),(9,21),(8,22),(6,18),(6,7),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s85 : SubR 23622411670 6 :=
  permSubRefuteBy [(22,34),(20,32),(19,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s86 : SubR 40802347430 6 :=
  permSubRefuteBy [(1,35),(13,32),(19,31),(2,17),(2,11),(13,20),(0,11),(8,12),(0,18),(0,4),(4,7),(2,16),(1,22),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s87 : SubR 57996217728 6 :=
  permSubRefuteBy [(0,5),(1,5),(1,35),(3,34),(0,32),(5,31),(21,22),(18,23),(18,20),(5,24),(3,27),(1,29),(0,25),(5,11),(3,10),(1,8),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56
lemma s88 : SubR 22554084693 6 :=
  permSubRefuteBy [(9,15),(9,19),(21,34),(19,32),(7,13),(15,30),(9,22),(10,13),(4,7),(10,18),(2,9),(7,12),(0,7),(4,20),(2,14),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s89 : SubR 52626197617 6 :=
  permSubRefuteBy [(3,21),(3,4),(21,35),(4,34),(0,3),(10,18),(9,30),(0,23),(4,20),(3,11),(2,5),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s90 : SubR 53700201650 6 :=
  permSubRefuteBy [(9,18),(21,35),(3,34),(0,6),(18,31),(6,22),(3,4),(9,23),(0,19),(3,10),(6,11),(4,20),(2,4),(3,7),(2,5),(0,8),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s91 : SubR 55848209716 6 :=
  permSubRefuteBy [(1,19),(4,13),(4,16),(19,35),(1,34),(16,32),(13,23),(11,13),(1,10),(0,11),(10,18),(1,12),(0,2),(4,20),(2,14),(1,8),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s92 : SubR 7518056896 6 :=
  permSubRefuteBy [(15,21),(21,32),(15,31),(13,20),(9,30),(8,12),(7,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s93 : SubR 22554170688 6 :=
  permSubRefuteBy [(9,15),(9,19),(21,34),(9,13),(19,32),(9,20),(15,30),(13,22),(7,18),(9,16),(8,12),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma s94 : SubR 37590284480 6 :=
  permSubRefuteBy [(3,9),(3,4),(9,35),(21,31),(4,30),(9,22),(3,10),(2,3),(4,20),(3,8),(0,2),(10,23),(9,19),(8,17),(0,18),(4,13),(3,12),(2,11),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s95 : SubR 40812308864 6 :=
  permSubRefuteBy [(1,13),(13,19),(1,4),(19,35),(13,16),(19,22),(4,32),(2,4),(16,31),(13,20),(1,23),(0,2),(1,12),(0,18),(4,17),(2,11),(1,8),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s96 : SubR 52626398272 6 :=
  permSubRefuteBy [(3,21),(21,35),(3,34),(2,4),(3,20),(2,8),(10,18),(9,30),(8,23),(4,17),(3,16),(2,12),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s97 : SubR 55848422656 6 :=
  permSubRefuteBy [(1,19),(19,35),(1,34),(2,4),(16,20),(13,32),(2,23),(0,2),(1,18),(0,12),(4,17),(2,11),(1,10),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s98 : SubR 23991420310 6 :=
  permSubRefuteBy [(22,34),(20,32),(19,31),(16,28),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s99 : SubR 38177484800 6 :=
  permSubRefuteBy [(3,9),(0,9),(9,18),(0,6),(4,6),(4,35),(21,31),(3,30),(4,22),(10,18),(2,3),(2,20),(0,8),(10,29),(9,25),(8,24),(6,23),(4,19),(3,17),(2,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma s100 : SubR 44722196480 6 :=
  permSubRefuteBy [(3,21),(0,9),(0,18),(21,35),(21,22),(3,33),(10,18),(2,3),(2,20),(0,8),(10,30),(9,29),(8,27),(6,24),(4,23),(3,17),(2,15),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
def l101 : List (ℕ × ℕ) := [(6030807,8),(6123543,7),(1864135,7),(5858710,7),(6124992,7),(1864128,6),(5592384,6),(5058579,6)]
def g101 : ℕ := 0x820820820820
def b101 : ℕ := 0x8a28a1861860
def m101 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w101 : List W := mkIw 6125015 1402004 l101
abbrev f101 := fnN true 6125015 1402004 4723011 m101 g101
abbrev r101 := rsN m101 g101 b101 8 w101
lemma c101 : chkN 6125015 1402004 4723011 m101 g101 b101 8 l101 w101 = true := by decide +kernel
lemma q9: Q r101 (f101 8) := by decide +kernel
lemma s101 : SubR 6125015 8 := pSub c101 (ball_cons s31 (ball_cons s38 (ball_cons s45 (ball_cons s46 (ball_cons s42 (ball_cons s9 (ball_cons s11 (ball_cons s7 ball_nil)))))))) q9
def l102 : List (ℕ × ℕ) := [(4981971,6),(5058579,6),(6656025,6),(2929344,6),(6657600,6)]
def g102 : ℕ := 0x20820820
def b102 : ℕ := 0x21861861
def m102 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w102 : List W := mkIw 7190235 369808 l102
lemma s102 : SubR 7190235 7 :=
  eSub 7190235 369808 6820427 m102 g102 b102 7 l102 w102 (by decide +kernel) (ball_cons s1 (ball_cons s7 (ball_cons s8 (ball_cons s10 (ball_cons s12 ball_nil))))) (by decide +kernel)
def l103 : List (ℕ × ℕ) := [(7720989,7),(7722816,7),(7604061,7)]
def g103 : ℕ := 0x20820
def b103 : ℕ := 0x20820
def m103 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w103 : List W := mkIw 7722845 1426452 l103
lemma s103 : SubR 7722845 7 :=
  eSub 7722845 1426452 6296393 m103 g103 b103 7 l103 w103 (by decide +kernel) (ball_cons s39 (ball_cons s43 (ball_cons s32 ball_nil))) (by decide +kernel)
def l104 : List (ℕ × ℕ) := [(5858710,7),(7866270,7)]
def g104 : ℕ := 0x820
def b104 : ℕ := 0x820
def m104 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w104 : List W := mkIw 7989150 1172628 l104
abbrev f104 := fnN true 7989150 1172628 6816522 m104 g104
abbrev r104 := rsN m104 g104 b104 7 w104
lemma c104 : chkN 7989150 1172628 6816522 m104 g104 b104 7 l104 w104 = true := by decide +kernel
lemma q10: Q r104 (f104 7) := by decide +kernel
lemma s104 : SubR 7989150 7 := pSub c104 (ball_cons s46 (ball_cons s33 ball_nil)) q10
lemma s105 : SubR 13581555 8 :=
  permSubRefuteBy [(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
lemma s106 : SubR 15445690 7 :=
  permSubRefuteBy [(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
def l107 : List (ℕ × ℕ) := [(771754926,7),(654313959,7)]
def g107 : ℕ := 0x820
def b107 : ℕ := 0x820
def m107 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w107 : List W := mkIw 788532207 234881188 l107
lemma s107 : SubR 788532207 7 :=
  eSub 788532207 234881188 553651019 m107 g107 b107 7 l107 w107 (by decide +kernel) (ball_cons s49 (ball_cons s48 ball_nil)) (by decide +kernel)
def l108 : List (ℕ × ℕ) := [(905973174,7),(654313959,7)]
def g108 : ℕ := 0x820
def b108 : ℕ := 0x820
def m108 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w108 : List W := mkIw 922750455 369099956 l108
lemma s108 : SubR 922750455 7 :=
  eSub 922750455 369099956 553650499 m108 g108 b108 7 l108 w108 (by decide +kernel) (ball_cons s50 (ball_cons s48 ball_nil)) (by decide +kernel)
def l109 : List (ℕ × ℕ) := [(973082298,7),(771754926,7),(905973174,7)]
def g109 : ℕ := 0x20820
def b109 : ℕ := 0x20820
def m109 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w109 : List W := mkIw 1040191422 503317684 l109
lemma s109 : SubR 1040191422 7 :=
  eSub 1040191422 503317684 536873738 m109 g109 b109 7 l109 w109 (by decide +kernel) (ball_cons s51 (ball_cons s49 (ball_cons s50 ball_nil))) (by decide +kernel)
def l110 : List (ℕ × ℕ) := [(637692326,7),(654313959,7)]
def g110 : ℕ := 0x820
def b110 : ℕ := 0x820
def m110 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w110 : List W := mkIw 654473703 100819108 l110
abbrev f110 := fnN true 654473703 100819108 553654595 m110 g110
abbrev r110 := rsN m110 g110 b110 7 w110
lemma c110 : chkN 654473703 100819108 553654595 m110 g110 b110 7 l110 w110 = true := by decide +kernel
lemma q11: Q r110 (f110 7) := by decide +kernel
lemma s110 : SubR 654473703 7 := pSub c110 (ball_cons s52 (ball_cons s48 ball_nil)) q11
def l111 : List (ℕ × ℕ) := [(704817834,7),(704645802,6)]
def g111 : ℕ := 0x820
def b111 : ℕ := 0x860
def m111 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w111 : List W := mkIw 721599211 167944352 l111
abbrev f111 := fnN true 721599211 167944352 553654859 m111 g111
abbrev r111 := rsN m111 g111 b111 7 w111
lemma c111 : chkN 721599211 167944352 553654859 m111 g111 b111 7 l111 w111 = true := by decide +kernel
lemma q12: Q r111 (f111 7) := by decide +kernel
lemma s111 : SubR 721599211 7 := pSub c111 (ball_cons s53 (ball_cons s14 ball_nil)) q12
def l112 : List (ℕ × ℕ) := [(704817834,7),(771754926,7),(637692326,7)]
def g112 : ℕ := 0x20820
def b112 : ℕ := 0x20820
def m112 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w112 : List W := mkIw 771943342 235069604 l112
lemma s112 : SubR 771943342 7 :=
  eSub 771943342 235069604 536873738 m112 g112 b112 7 l112 w112 (by decide +kernel) (ball_cons s53 (ball_cons s49 (ball_cons s52 ball_nil))) (by decide +kernel)
def l113 : List (ℕ × ℕ) := [(973082298,7),(704817834,7)]
def g113 : ℕ := 0x820
def b113 : ℕ := 0x820
def m113 : ℕ := Nat.sub (Nat.shiftLeft 1 55) 1
def w113 : List W := mkIw 973319866 436446384 l113
abbrev f113 := fnN true 973319866 436446384 536873482 m113 g113
abbrev r113 := rsN m113 g113 b113 7 w113
lemma c113 : chkN 973319866 436446384 536873482 m113 g113 b113 7 l113 w113 = true := by decide +kernel
lemma q13: Q r113 (f113 7) := by decide +kernel
lemma s113 : SubR 973319866 7 := pSub c113 (ball_cons s51 (ball_cons s53 ball_nil)) q13
def l114 : List (ℕ × ℕ) := [(869007411,8),(391905303,7),(664535079,7),(903086133,7),(920125494,7)]
def g114 : ℕ := 0x20820820
def b114 : ℕ := 0x21861860
def m114 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w114 : List W := mkIw 937164855 378798132 l114
abbrev f114 := fnN true 937164855 378798132 558366723 m114 g114
abbrev r114 := rsN m114 g114 b114 8 w114
lemma c114 : chkN 937164855 378798132 558366723 m114 g114 b114 8 l114 w114 = true := by decide +kernel
lemma q14: Q r114 (f114 8) := by decide +kernel
lemma s114 : SubR 937164855 8 := pSub c114 (ball_cons s58 (ball_cons s54 (ball_cons s55 (ball_cons s59 (ball_cons s60 ball_nil))))) q14
lemma s115 : SubR 391906775 8 :=
  permSubRefuteBy [(16,28),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
def l116 : List (ℕ × ℕ) := [(664535079,7),(119275975,7),(647498150,7),(596379875,7),(654313959,7),(637536678,6),(119275968,6),(647498112,6),(1835463,6),(9177315,6),(596377635,6)]
def g116 : ℕ := 0x20820820820820820
def b116 : ℕ := 0x228a28a28a1861861
def m116 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w116 : List W := mkIw 664537575 110362788 l116
abbrev f116 := fnN true 664537575 110362788 554174787 m116 g116
abbrev r116 := rsN m116 g116 b116 8 w116
lemma c116 : chkN 664537575 110362788 554174787 m116 g116 b116 8 l116 w116 = true := by decide +kernel
lemma q15: Q r116 (f116 8) := by decide +kernel
lemma s116 : SubR 664537575 8 := pSub c116 (ball_cons s55 (ball_cons s69 (ball_cons s72 (ball_cons s71 (ball_cons s48 (ball_cons s13 (ball_cons s18 (ball_cons s21 (ball_cons s0 (ball_cons s4 (ball_cons s15 ball_nil))))))))))) q15
lemma s117 : SubR 766774125 7 :=
  permSubRefuteBy [(17,26),(17,25),(17,23),(1,21),(13,20),(7,18),(11,24),(7,12),(7,8),(5,27),(1,15),(1,2),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
def l118 : List (ℕ × ℕ) := [(905973174,7),(920125494,7),(374867350,7),(886050100,7),(14159286,7),(920128896,7),(5768598,6),(13110450,6),(637536678,6),(851968050,6),(647498112,6),(886050048,6)]
def g118 : ℕ := 0x820820820820820820
def b118 : ℕ := 0x8a28a28a2861861861
def m118 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w118 : List W := mkIw 920128950 378537140 l118
abbrev f118 := fnN true 920128950 378537140 541591810 m118 g118
abbrev r118 := rsN m118 g118 b118 8 w118
lemma c118 : chkN 920128950 378537140 541591810 m118 g118 b118 8 l118 w118 = true := by decide +kernel
lemma q16: Q r118 (f118 8) := by decide +kernel
lemma s118 : SubR 920128950 8 := pSub c118 (ball_cons s50 (ball_cons s60 (ball_cons s70 (ball_cons s74 (ball_cons s35 (ball_cons s66 (ball_cons s3 (ball_cons s6 (ball_cons s13 (ball_cons s17 (ball_cons s21 (ball_cons s23 ball_nil)))))))))))) q16
def l119 : List (ℕ × ℕ) := [(971243577,8),(954207800,7),(971247168,7),(14945913,7),(12848241,6),(698613801,6),(425985600,6),(954207744,6)]
def g119 : ℕ := 0x820820820820
def b119 : ℕ := 0x8a28a2861860
def m119 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w119 : List W := mkIw 971247225 411305008 l119
abbrev f119 := fnN true 971247225 411305008 559942217 m119 g119
abbrev r119 := rsN m119 g119 b119 8 w119
lemma c119 : chkN 971247225 411305008 559942217 m119 g119 b119 8 l119 w119 = true := by decide +kernel
lemma q17: Q r119 (f119 8) := by decide +kernel
lemma s119 : SubR 971247225 8 := pSub c119 (ball_cons s61 (ball_cons s75 (ball_cons s67 (ball_cons s36 (ball_cons s5 (ball_cons s16 (ball_cons s20 (ball_cons s24 ball_nil)))))))) q17
lemma s120 : SubR 988286650 8 :=
  permSubRefuteBy [(20,28),(18,27),(7,23),(8,20),(6,18),(20,22),(11,19),(18,21),(1,11),(2,8),(0,6),(8,10),(5,7),(6,9),(5,25),(2,26),(0,24),(2,4),(1,29),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
def l121 : List (ℕ × ℕ) := [(1022365440,7),(954207800,7),(1022361660,7),(886050100,7)]
def g121 : ℕ := 0x820820
def b121 : ℕ := 0x820820
def m121 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w121 : List W := mkIw 1022365500 479200308 l121
lemma s121 : SubR 1022365500 7 :=
  eSub 1022365500 479200308 543165192 m121 g121 b121 7 l121 w121 (by decide +kernel) (ball_cons s68 (ball_cons s75 (ball_cons s62 (ball_cons s74 ball_nil)))) (by decide +kernel)
lemma s122 : SubR 869216307 8 :=
  permSubRefuteBy [(8,10),(7,10),(6,8),(7,20),(20,29),(6,14),(14,28),(10,25),(8,24),(7,23),(6,17),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
lemma s123 : SubR 971477049 8 :=
  permSubRefuteBy [(8,10),(10,20),(8,19),(20,29),(19,28),(7,14),(6,13),(14,27),(13,24),(10,23),(8,21),(7,17),(6,15),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
lemma s124 : SubR 732871360 8 :=
  permSubRefuteBy [(5,27),(23,25),(1,5),(5,21),(1,26),(2,5),(2,20),(1,8),(11,24),(8,17),(7,18),(5,15),(2,13),(1,12),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma s125 : SubR 766958400 7 :=
  permSubRefuteBy [(5,27),(5,25),(5,13),(1,7),(17,26),(1,2),(13,23),(11,24),(8,12),(7,21),(5,20),(2,18),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
lemma s126 : SubR 971480640 8 :=
  permSubRefuteBy [(5,23),(5,28),(23,27),(23,25),(1,19),(1,22),(19,21),(1,7),(5,26),(7,20),(2,5),(2,8),(11,24),(1,18),(8,17),(7,16),(5,15),(2,12),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma s127 : SubR 1022611200 7 :=
  permSubRefuteBy [(25,28),(3,5),(2,3),(2,13),(13,23),(1,7),(7,22),(5,21),(3,20),(2,16),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s128 : SubR 954437176 7 :=
  permSubRefuteBy [(1,25),(1,7),(7,23),(22,25),(5,23),(22,29),(4,7),(5,28),(1,10),(3,11),(10,27),(3,21),(7,17),(2,5),(4,26),(3,8),(2,16),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s129 : SubR 66571997118 7 :=
  permSubRefuteBy [(8,9),(6,9),(6,7),(8,35),(7,34),(9,33),(6,32),(11,31),(3,11),(2,6),(0,9),(1,8),(5,7),(6,10),(5,27),(0,26),(3,24),(2,25),(1,29),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
lemma s130 : SubR 24696157655 7 :=
  permSubRefuteBy [(8,34),(7,32),(11,31),(6,30),(14,16),(13,14),(13,17),(10,11),(2,10),(1,8),(5,7),(0,6),(4,5),(4,26),(2,25),(1,29),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
lemma s131 : SubR 32212379550 7 :=
  permSubRefuteBy [(22,34),(21,33),(20,32),(19,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma s132 : SubR 41876093415 7 :=
  permSubRefuteBy [(9,35),(7,32),(11,31),(6,30),(14,15),(13,14),(13,17),(3,11),(8,9),(1,8),(5,7),(0,6),(5,27),(2,3),(2,25),(1,29),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
lemma s133 : SubR 57982283190 7 :=
  permSubRefuteBy [(8,9),(7,9),(9,11),(8,35),(7,34),(11,32),(9,31),(14,15),(15,16),(13,14),(13,17),(3,11),(2,9),(9,10),(1,8),(5,7),(5,27),(3,26),(3,4),(2,25),(1,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s134 : SubR 24702092759 8 :=
  permSubRefuteBy [(6,9),(11,34),(10,32),(9,31),(6,30),(10,20),(11,29),(6,19),(20,28),(19,24),(9,27),(8,11),(10,23),(7,9),(8,22),(7,18),(6,21),(2,5),(2,4),(0,1),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s119
lemma s135 : SubR 41886157287 7 :=
  permSubRefuteBy [(1,4),(0,4),(3,4),(0,35),(1,32),(3,16),(3,12),(4,15),(16,31),(15,30),(13,23),(12,20),(3,19),(3,11),(0,8),(8,22),(4,18),(1,21),(4,7),(4,5),(2,3),(2,10),(1,6),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s136 : SubR 56922213749 7 :=
  permSubRefuteBy [(3,21),(3,9),(4,9),(21,35),(4,16),(16,34),(15,32),(3,30),(9,23),(0,9),(10,18),(9,11),(0,12),(2,3),(4,20),(3,5),(2,14),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
lemma s137 : SubR 57996217782 8 :=
  permSubRefuteBy [(0,24),(18,24),(6,24),(18,35),(0,34),(6,32),(24,31),(18,29),(5,23),(18,22),(1,11),(6,25),(1,19),(6,10),(2,5),(0,26),(2,20),(1,8),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma s138 : SubR 64440241980 7 :=
  permSubRefuteBy [(6,11),(7,9),(7,35),(6,34),(11,33),(9,32),(6,27),(7,29),(9,24),(11,25),(6,23),(7,22),(9,21),(11,20),(3,11),(5,7),(0,9),(1,6),(7,10),(6,8),(5,15),(1,17),(3,12),(0,13),(1,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
lemma s139 : SubR 54774411315 7 :=
  permSubRefuteBy [(0,24),(12,35),(0,34),(6,31),(24,30),(12,29),(11,12),(5,17),(13,17),(6,25),(5,23),(7,13),(1,12),(11,22),(1,19),(7,18),(6,16),(5,15),(0,27),(0,4),(1,9),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
lemma s140 : SubR 61218459705 7 :=
  permSubRefuteBy [(12,24),(0,24),(0,35),(12,34),(6,33),(24,30),(0,29),(0,11),(13,17),(6,25),(5,7),(13,23),(1,12),(11,22),(0,21),(7,18),(6,16),(5,15),(1,27),(0,9),(1,4),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
def l141 : List (ℕ × ℕ) := [(40812308864,7),(55848422656,7),(57996217728,7)]
def g141 : ℕ := 0x20820
def b141 : ℕ := 0x20820
def m141 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w141 : List W := mkIw 57996438912 4304626816 l141
abbrev f141 := fnN true 57996438912 4304626816 53691812096 m141 g141
abbrev r141 := rsN m141 g141 b141 7 w141
lemma c141 : chkN 57996438912 4304626816 53691812096 m141 g141 b141 7 l141 w141 = true := by decide +kernel
lemma q18: Q r141 (f141 7) := by decide +kernel
lemma s141 : SubR 57996438912 7 := pSub c141 (ball_cons s95 (ball_cons s97 (ball_cons s87 ball_nil))) q18
lemma s142 : SubR 37590284515 7 :=
  permSubRefuteBy [(6,24),(6,35),(0,31),(24,30),(19,24),(23,25),(1,19),(0,7),(1,26),(1,2),(2,8),(6,29),(0,18),(8,17),(5,7),(6,11),(5,27),(1,13),(2,12),(1,3),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
lemma s143 : SubR 53700406450 7 :=
  permSubRefuteBy [(0,24),(24,35),(0,34),(6,31),(0,23),(22,24),(5,23),(22,29),(4,6),(5,28),(0,10),(1,11),(10,25),(1,19),(6,17),(2,5),(4,26),(2,16),(1,8),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
lemma s144 : SubR 63250108090 7 :=
  permSubRefuteBy [(0,12),(12,24),(12,13),(24,35),(0,34),(6,33),(13,31),(12,28),(6,15),(7,27),(6,10),(0,17),(3,11),(1,29),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
def m145 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w145 : List W := [⟨60,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0x0,0x0,0x0⟩,⟨3840,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0x0,0x0,0x0⟩,⟨1006632960,0xffffff00000000,pn_0,0xefefef00000000,pn_1,0x0,0x0,0x0⟩,⟨64424509440,pn_2,pn_3,pn_4,pn_5,0x0,0x0,0x0⟩,⟨4362076420,pn_6,0x202020202020202,pn_7,pn_8,0x0,0x0,0x0⟩,⟨8724152840,0xff0000000000,pn_9,0xda0000000000,pn_10,0x0,0x0,0x0⟩,⟨17448305680,0xff0000ff00ff00,pn_11,0xbf0000bf00bf00,pn_12,0x0,0x0,0x0⟩,⟨34896611360,0xff0000,pn_13,0x670000,pn_14,0x0,0x0,0x0⟩]
abbrev f145 := fnN true 65431146300 4764730420 60666415880 m145 0
def r145 := cachedRoots w145 0 [119,123,125,126,127,183,187,189,190,191,215,219,221,222,223,231,235,237,238,239,247,251,253,254,255]
lemma rc145 : r145 = rsN m145 0 0 8 w145 := by decide +kernel
lemma c145 : chkN 65431146300 4764730420 60666415880 m145 0 0 8 [] w145 = true := by decide +kernel
lemma q19: Q (T r145 2) (f145 8) := by decide +kernel
lemma q20: Q (S r145 2 2) (f145 8) := by decide +kernel
lemma q21: Q (S r145 4 4) (f145 8) := by decide +kernel
lemma q22: Q (S r145 8 3) (f145 8) := by decide +kernel
lemma q23: Q (S r145 11 3) (f145 8) := by decide +kernel
lemma q24: Q (S r145 14 4) (f145 8) := by decide +kernel
lemma q25: Q (S r145 18 6) (f145 8) := by decide +kernel
lemma q26: Q (D r145 24) (f145 8) := by decide +kernel
lemma q27: Q r145 (f145 8) := qa 2 q19 (qb 2 2 q20 (qb 4 4 q21 (qb 8 3 q22 (qb 11 3 q23 (qb 14 4 q24 (qb 18 6 q25 q26))))))
lemma s145 : SubR 65431146300 8 := pSub c145 ball_nil (rootChecked rc145 q27)
lemma s146 : SubR 57811402805 7 :=
  permSubRefuteBy [(3,15),(15,21),(1,3),(3,7),(3,13),(9,19),(1,2),(1,8),(21,35),(7,14),(19,34),(7,20),(2,32),(15,30),(14,29),(13,28),(3,26),(9,24),(8,23),(7,18),(3,4),(4,10),(3,5),(2,16),(0,1),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma s147 : SubR 58902183990 7 :=
  permSubRefuteBy [(9,21),(2,3),(9,14),(8,20),(21,35),(13,20),(2,34),(15,32),(14,31),(13,29),(3,28),(9,26),(8,25),(7,23),(3,10),(3,5),(2,16),(1,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma s148 : SubR 42540625920 7 :=
  permSubRefuteBy [(3,9),(15,21),(1,9),(9,13),(7,19),(1,35),(21,32),(3,14),(8,19),(3,20),(2,4),(14,31),(15,30),(14,16),(10,13),(1,22),(10,29),(9,26),(8,25),(7,24),(4,23),(3,18),(2,17),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma s149 : SubR 57811619840 7 :=
  permSubRefuteBy [(3,21),(1,3),(7,9),(1,13),(7,19),(1,8),(21,35),(3,14),(19,34),(3,20),(2,4),(10,14),(15,32),(14,16),(13,30),(1,22),(10,29),(9,28),(8,26),(7,24),(4,23),(3,18),(2,17),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
def l150 : List (ℕ × ℕ) := [(6125015,9),(7989150,8),(7720989,7),(3994560,7),(7722816,7),(7604061,7),(7866270,7),(1835463,6),(4981971,6),(6656025,6),(2929344,6)]
def g150 : ℕ := 0x20820820820820820
def b150 : ℕ := 0x238e38e28a28a2860
def m150 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w150 : List W := mkIw 8255455 1434772 l150
abbrev f150 := fnN true 8255455 1434772 6820683 m150 g150
abbrev r150 := rsN m150 g150 b150 9 w150
lemma c150 : chkN 8255455 1434772 6820683 m150 g150 b150 9 l150 w150 = true := by decide +kernel
lemma q28: Q r150 (f150 9) := by decide +kernel
lemma s150 : SubR 8255455 9 := pSub c150 (ball_cons s101 (ball_cons s104 (ball_cons s39 (ball_cons s41 (ball_cons s43 (ball_cons s32 (ball_cons s33 (ball_cons s0 (ball_cons s1 (ball_cons s8 (ball_cons s10 ball_nil))))))))))) q28
lemma s151 : SubR 15711995 9 :=
  permSubRefuteBy [(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
def l152 : List (ℕ × ℕ) := [(1040191422,8),(771943342,8),(973319866,8)]
def g152 : ℕ := 0x20820
def b152 : ℕ := 0x20820
def m152 : ℕ := Nat.sub (Nat.shiftLeft 1 84) 1
def w152 : List W := mkIw 1040445374 503571636 l152
lemma s152 : SubR 1040445374 8 :=
  eSub 1040445374 503571636 536873738 m152 g152 b152 8 l152 w152 (by decide +kernel) (ball_cons s109 (ball_cons s112 (ball_cons s113 ball_nil))) (by decide +kernel)
lemma s153 : SubR 528222175 9 :=
  permSubRefuteBy [(16,28),(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
def l154 : List (ℕ × ℕ) := [(664537575,9),(766774125,8),(766771245,7),(771754926,7),(255591360,7),(783813504,7),(732692523,7),(732695232,7),(715655850,7),(1835463,6),(9177315,6),(187433664,6)]
def g154 : ℕ := 0x820820820820820820
def b154 : ℕ := 0x8e38e28a28a28a2860
def m154 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w154 : List W := mkIw 800852975 244580516 l154
abbrev f154 := fnN true 800852975 244580516 556272459 m154 g154
abbrev r154 := rsN m154 g154 b154 9 w154
lemma c154 : chkN 800852975 244580516 556272459 m154 g154 b154 9 l154 w154 = true := by decide +kernel
lemma q29: Q r154 (f154 9) := by decide +kernel
lemma s154 : SubR 800852975 9 := pSub c154 (ball_cons s116 (ball_cons s117 (ball_cons s57 (ball_cons s49 (ball_cons s63 (ball_cons s65 (ball_cons s56 (ball_cons s64 (ball_cons s73 (ball_cons s0 (ball_cons s4 (ball_cons s19 ball_nil)))))))))))) q29
def l155 : List (ℕ × ℕ) := [(869216307,9),(937164855,9),(6123543,7),(920125494,7),(664694784,7),(903303168,7)]
def g155 : ℕ := 0x820820820
def b155 : ℕ := 0x8a28a2820
def m155 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w155 : List W := mkIw 937390135 379019316 l155
abbrev f155 := fnN true 937390135 379019316 558370819 m155 g155
abbrev r155 := rsN m155 g155 b155 9 w155
lemma c155 : chkN 937390135 379019316 558370819 m155 g155 b155 9 l155 w155 = true := by decide +kernel
lemma q30: Q r155 (f155 9) := by decide +kernel
lemma s155 : SubR 937390135 9 := pSub c155 (ball_cons s122 (ball_cons s114 (ball_cons s38 (ball_cons s60 (ball_cons s76 (ball_cons s78 ball_nil)))))) q30
def l156 : List (ℕ × ℕ) := [(732871360,9),(766958400,8),(3994560,7),(664694784,7),(766955520,7),(647653760,7),(1864128,6),(119275968,6),(647498112,6)]
def g156 : ℕ := 0x20820820820820
def b156 : ℕ := 0x238e38a28a2860
def m156 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w156 : List W := mkIw 801045440 244768896 l156
abbrev f156 := fnN true 801045440 244768896 556276544 m156 g156
abbrev r156 := rsN m156 g156 b156 9 w156
lemma c156 : chkN 801045440 244768896 556276544 m156 g156 b156 9 l156 w156 = true := by decide +kernel
lemma q31: Q r156 (f156 9) := by decide +kernel
lemma s156 : SubR 801045440 9 := pSub c156 (ball_cons s124 (ball_cons s125 (ball_cons s41 (ball_cons s76 (ball_cons s77 (ball_cons s81 (ball_cons s9 (ball_cons s18 (ball_cons s21 ball_nil))))))))) q31
lemma s157 : SubR 664697319 9 :=
  permSubRefuteBy [(23,25),(17,26),(1,2),(13,20),(11,24),(8,12),(7,18),(5,27),(2,15),(1,21),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s156
def l158 : List (ℕ × ℕ) := [(988286650,9),(954437176,8),(15445690,8),(973319866,8),(704817834,7),(715827840,7),(954437120,7),(13315250,7),(852172850,7),(954433592,7)]
def g158 : ℕ := 0x820820820820820
def b158 : ℕ := 0x8a28a28a2861860
def m158 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w158 : List W := mkIw 988524218 444834992 l158
abbrev f158 := fnN true 988524218 444834992 543689226 m158 g158
abbrev r158 := rsN m158 g158 b158 9 w158
lemma c158 : chkN 988524218 444834992 543689226 m158 g158 b158 9 l158 w158 = true := by decide +kernel
lemma q32: Q r158 (f158 9) := by decide +kernel
lemma s158 : SubR 988524218 9 := pSub c158 (ball_cons s120 (ball_cons s128 (ball_cons s106 (ball_cons s113 (ball_cons s53 (ball_cons s82 (ball_cons s83 (ball_cons s47 (ball_cons s79 (ball_cons s80 ball_nil)))))))))) q32
def l159 : List (ℕ × ℕ) := [(1022365500,8),(1022611200,8),(954437176,8)]
def g159 : ℕ := 0x20820
def b159 : ℕ := 0x20820
def m159 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w159 : List W := mkIw 1022611260 479446068 l159
lemma s159 : SubR 1022611260 8 :=
  eSub 1022611260 479446068 543165192 m159 g159 b159 8 l159 w159 (by decide +kernel) (ball_cons s121 (ball_cons s127 (ball_cons s128 ball_nil))) (by decide +kernel)
def l160 : List (ℕ × ℕ) := [(32212379550,8),(24696157655,8)]
def g160 : ℕ := 0x820
def b160 : ℕ := 0x820
def m160 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w160 : List W := mkIw 33286125535 4295091348 l160
lemma s160 : SubR 33286125535 8 :=
  eSub 33286125535 4295091348 28991034187 m160 g160 b160 8 l160 w160 (by decide +kernel) (ball_cons s131 (ball_cons s130 ball_nil)) (by decide +kernel)
def l161 : List (ℕ × ℕ) := [(57982283190,8),(66571997118,8),(32212379550,8)]
def g161 : ℕ := 0x20820
def b161 : ℕ := 0x20820
def m161 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w161 : List W := mkIw 66572251070 4295222452 l161
lemma s161 : SubR 66572251070 8 :=
  eSub 66572251070 4295222452 62277028618 m161 g161 b161 8 l161 w161 (by decide +kernel) (ball_cons s133 (ball_cons s129 (ball_cons s131 ball_nil))) (by decide +kernel)
def l162 : List (ℕ × ℕ) := [(41886157287,8),(1835463,6),(9177315,6),(40802191782,6),(7518028224,6),(40812153216,6)]
def g162 : ℕ := 0x820820820
def b162 : ℕ := 0x8a28a28a0
def m162 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w162 : List W := mkIw 50478189551 4304666788 l162
abbrev f162 := fnN true 50478189551 4304666788 46173522763 m162 g162
abbrev r162 := rsN m162 g162 b162 8 w162
lemma c162 : chkN 50478189551 4304666788 46173522763 m162 g162 b162 8 l162 w162 = true := by decide +kernel
lemma q33: Q r162 (f162 8) := by decide +kernel
lemma s162 : SubR 50478189551 8 := pSub c162 (ball_cons s135 (ball_cons s0 (ball_cons s4 (ball_cons s26 (ball_cons s27 (ball_cons s29 ball_nil)))))) q33
def l163 : List (ℕ × ℕ) := [(56922213749,8),(64440241980,8),(7604061,7),(14945913,7)]
def g163 : ℕ := 0x820820
def b163 : ℕ := 0x861820
def m163 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w163 : List W := mkIw 65514246013 4304667700 l163
lemma s163 : SubR 65514246013 8 :=
  eSub 65514246013 4304667700 61209578313 m163 g163 b163 8 l163 w163 (by decide +kernel) (ball_cons s136 (ball_cons s138 (ball_cons s32 (ball_cons s36 ball_nil)))) (by decide +kernel)
def l164 : List (ℕ × ℕ) := [(54774411315,8),(6123543,7)]
def g164 : ℕ := 0x820
def b164 : ℕ := 0x860
def m164 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w164 : List W := mkIw 59070443575 4304887860 l164
abbrev f164 := fnN true 59070443575 4304887860 54765555715 m164 g164
abbrev r164 := rsN m164 g164 b164 8 w164
lemma c164 : chkN 59070443575 4304887860 54765555715 m164 g164 b164 8 l164 w164 = true := by decide +kernel
lemma q34: Q r164 (f164 8) := by decide +kernel
lemma s164 : SubR 59070443575 8 := pSub c164 (ball_cons s139 (ball_cons s38 ball_nil)) q34
lemma s165 : SubR 65514491965 8 :=
  permSubRefuteBy [(31,33),(19,21),(13,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
def l166 : List (ℕ × ℕ) := [(6125015,9),(24702092759,9)]
def g166 : ℕ := 0x820
def b166 : ℕ := 0x820
def m166 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w166 : List W := mkIw 24702186967 4296369300 l166
lemma s166 : SubR 24702186967 9 :=
  eSub 24702186967 4296369300 20405817667 m166 g166 b166 9 l166 w166 (by decide +kernel) (ball_cons s101 (ball_cons s134 ball_nil)) (by decide +kernel)
lemma s167 : SubR 28998219483 8 :=
  permSubRefuteBy [(21,34),(3,21),(3,9),(16,22),(19,22),(21,31),(15,16),(1,19),(1,7),(16,20),(15,32),(1,2),(1,13),(7,23),(9,35),(8,12),(5,7),(1,11),(5,10),(2,18),(3,30),(2,4),(0,1),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
def l168 : List (ℕ × ℕ) := [(13581555,9),(13372659,8),(37590284515,8),(53700406450,8),(54774411315,8),(52626197617,7),(53700201650,7),(37590284480,7),(52626398272,7),(4981971,6),(5058579,6)]
def g168 : ℕ := 0x20820820820820820
def b168 : ℕ := 0x238e28a28a1861860
def m168 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w168 : List W := mkIw 54774414579 8856752 l168
abbrev f168 := fnN true 54774414579 8856752 54765557827 m168 g168
abbrev r168 := rsN m168 g168 b168 9 w168
lemma c168 : chkN 54774414579 8856752 54765557827 m168 g168 b168 9 l168 w168 = true := by decide +kernel
lemma q35: Q (T r168 4) (f168 9) := by decide +kernel
lemma q36: Q (D r168 4) (f168 9) := by decide +kernel
lemma q37: Q r168 (f168 9) := qa 4 q35 q36
lemma s168 : SubR 54774414579 9 := pSub c168 (ball_cons s105 (ball_cons s34 (ball_cons s142 (ball_cons s143 (ball_cons s139 (ball_cons s89 (ball_cons s90 (ball_cons s94 (ball_cons s96 (ball_cons s1 (ball_cons s7 ball_nil))))))))))) q37
def l169 : List (ℕ × ℕ) := [(57996217782,9),(57982283190,8),(57996438912,8),(53700406450,8),(40812308864,7),(55848422656,7),(5858710,7),(13315250,7),(23622411670,7)]
def g169 : ℕ := 0x20820820820820
def b169 : ℕ := 0x228a28a2861860
def m169 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w169 : List W := mkIw 57996438966 4304626868 l169
abbrev f169 := fnN true 57996438966 4304626868 53691812098 m169 g169
abbrev r169 := rsN m169 g169 b169 9 w169
lemma c169 : chkN 57996438966 4304626868 53691812098 m169 g169 b169 9 l169 w169 = true := by decide +kernel
lemma q38: Q r169 (f169 9) := by decide +kernel
lemma s169 : SubR 57996438966 9 := pSub c169 (ball_cons s137 (ball_cons s133 (ball_cons s141 (ball_cons s143 (ball_cons s95 (ball_cons s97 (ball_cons s46 (ball_cons s47 (ball_cons s85 ball_nil))))))))) q38
lemma s170 : SubR 61218463353 8 :=
  permSubRefuteBy [(21,34),(2,17),(16,20),(2,32),(2,8),(10,18),(9,30),(8,15),(4,23),(3,35),(2,12),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s163
lemma s171 : SubR 64440487740 8 :=
  permSubRefuteBy [(1,19),(13,19),(31,33),(1,21),(21,34),(15,19),(11,13),(16,20),(15,32),(10,13),(1,9),(0,11),(10,18),(9,30),(1,12),(4,23),(0,35),(2,17),(1,8),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
def l172 : List (ℕ × ℕ) := [(65431146300,9),(63250108090,8),(973082298,7),(23991420310,7),(32212256670,7),(637536678,6),(23622321558,6),(40802191782,6)]
def g172 : ℕ := 0x820820820820
def b172 : ℕ := 0x8e38e28a2860
def m172 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w172 : List W := mkIw 67612184510 4798284980 l172
abbrev f172 := fnN true 67612184510 4798284980 62813899530 m172 g172
abbrev r172 := rsN m172 g172 b172 9 w172
lemma c172 : chkN 67612184510 4798284980 62813899530 m172 g172 b172 9 l172 w172 = true := by decide +kernel
lemma q39: Q r172 (f172 9) := by decide +kernel
lemma s172 : SubR 67612184510 9 := pSub c172 (ball_cons s145 (ball_cons s144 (ball_cons s51 (ball_cons s98 (ball_cons s84 (ball_cons s13 (ball_cons s25 (ball_cons s26 ball_nil)))))))) q39
lemma s173 : SubR 58888252854 8 :=
  permSubRefuteBy [(8,9),(8,10),(10,35),(5,10),(9,34),(8,32),(11,31),(10,25),(13,15),(14,16),(13,17),(11,21),(10,20),(7,9),(8,22),(7,23),(5,27),(4,26),(1,3),(2,28),(1,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s159
lemma s174 : SubR 25087968727 9 :=
  permSubRefuteBy [(16,28),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s166
lemma s175 : SubR 65446874940 9 :=
  permSubRefuteBy [(27,32),(7,23),(1,22),(7,31),(1,25),(9,35),(8,29),(7,21),(5,10),(3,34),(2,28),(1,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
lemma s176 : SubR 55630049331 9 :=
  permSubRefuteBy [(11,29),(10,28),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s168
lemma s177 : SubR 62174761017 9 :=
  permSubRefuteBy [(31,33),(7,11),(6,10),(7,19),(19,29),(6,13),(13,28),(11,27),(10,24),(7,21),(6,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s168
lemma s178 : SubR 49085340480 8 :=
  permSubRefuteBy [(3,35),(3,15),(15,29),(9,33),(1,29),(3,7),(15,31),(2,7),(1,8),(3,14),(2,32),(1,4),(14,27),(10,15),(14,16),(13,26),(8,34),(10,24),(6,9),(8,12),(7,23),(6,30),(4,21),(3,20),(2,18),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s160
def l179 : List (ℕ × ℕ) := [(15711995,10),(54774414579,10),(13372659,8),(61218463353,9),(28998219483,9),(37590284515,8),(53700406450,8),(61218459705,8),(15179328,7),(14945913,7),(15208122,7),(37590284480,7),(4981971,6),(9177315,6),(6656025,6),(2929344,6)]
def g179 : ℕ := 0x820820820820820820820820
def b179 : ℕ := 0x9249248e38e38a28a1862820
def m179 : ℕ := Nat.sub (Nat.shiftLeft 1 150) 1
def w179 : List W := [⟨59,0x3fffffff,pn_15,0x3ffc7ff8,pn_16,0x40000040001000000000000,0x0,0x40000040001000000000000⟩,⟨3776,0xfffffffc0000000,pn_17,0xff8fff1c0000000,pn_18,0x1000000000040000000000,0x0,0x1000000000040000000000⟩,⟨241664,pn_19,pn_20,pn_21,pn_22,0x41001040000000001000,0x0,0x41001040000000001000⟩,⟨15466496,pn_23,pn_24,pn_25,pn_26,0x0,0x0,0x0⟩,⟨63350767616,0x0,pn_27,0x0,pn_27,0x41041001041000000001001,0x0,0x41041001041000000001001⟩,⟨1074008129,pn_28,pn_29,pn_30,pn_31,0x1000001000000000,0x0,0x1000001000000000⟩,⟨2148016258,pn_32,pn_33,pn_34,pn_35,0x1000000041040000040000,0x0,0x1000000041040000040000⟩,⟨8592065032,pn_36,pn_37,pn_38,pn_39,0x41040000001040001040,0x0,0x41040000001040001040⟩,⟨17184130064,pn_40,pn_41,pn_42,pn_43,0x40040040000000040000000,0x0,0x40040040000000040000000⟩,⟨34368260128,pn_44,pn_45,pn_46,pn_47,0x41001000000000001000000,0x0,0x41001000000000001000000⟩]
abbrev f179 := fnN true 63366479611 8889520 63357590091 m179 g179
abbrev ex179 := expand_refute true 63366479611 8889520 63357590091 m179 g179
def r179 := cachedRoots w179 b179 [879]
lemma rc179 : r179 = rsN m179 g179 b179 10 w179 := by decide +kernel
lemma c179 : chkN 63366479611 8889520 63357590091 m179 g179 b179 10 l179 w179 = true := by decide +kernel
def q41: List St := E r179 true 63366479611 m179 g179 9
lemma q42: Q (T q41 9) (f179 9) := by decide +kernel
lemma q43: Q (S q41 9 4) (f179 9) := by decide +kernel
lemma q44: Q (S q41 13 2) (f179 9) := by decide +kernel
lemma q45: Q (D q41 15) (f179 9) := by decide +kernel
lemma q46: Q q41 (f179 9) := qa 9 q42 (qb 9 4 q43 (qb 13 2 q44 q45))
lemma q40: Q r179 (f179 10) := ex179 7 r179 (by decide +kernel) q46
lemma s179 : SubR 63366479611 10 := pSub c179 (ball_cons s151 (ball_cons s168 (ball_cons s34 (ball_cons s170 (ball_cons s167 (ball_cons s142 (ball_cons s143 (ball_cons s140 (ball_cons s44 (ball_cons s36 (ball_cons s37 (ball_cons s94 (ball_cons s1 (ball_cons s4 (ball_cons s8 (ball_cons s10 ball_nil)))))))))))))))) (rootChecked rc179 q40)
def l180 : List (ℕ × ℕ) := [(65514491965,9),(64440487740,9),(64440241980,8),(61218459705,8),(7720989,7),(15175737,7),(55848209716,7),(55848422656,7),(7722816,7),(15179328,7),(22554084693,7),(22554170688,7),(7604061,7),(14945913,7),(52626197617,7),(52626398272,7),(5506389,6),(12848241,6),(5592384,6),(6656025,6),(6657600,6),(22554084672,6),(55848209664,6)]
def g180 : ℕ := 0x20820820820820820820820820820820820
def b180 : ℕ := 0x249249249248e38e38e38e38e38e38a2861
def m180 : ℕ := Nat.sub (Nat.shiftLeft 1 156) 1
def w180 : List W := [⟨61,0x7fffffffff,pn_48,0x7ff3ff9ffc,pn_49,0x1041001000040000040041040000000000,0x0,0x1041001000040000040041040000000000⟩,⟨3904,0xfff8000000000,pn_50,0xfe18000000000,pn_51,0x40000000000000000000041040001,0x0,0x40000000000000000000041040001⟩,⟨249856,pn_52,pn_53,pn_54,pn_55,0x1040000041001041001000001000001000,0x0,0x1040000041001041001000001000001000⟩,⟨15990784,pn_56,pn_57,pn_58,pn_59,0x0,0x0,0x0⟩,⟨65498251264,pn_60,pn_61,pn_62,pn_63,0x1041041000041000041000041000000,0x0,0x1041041000041000041000041000000⟩,⟨1074008129,pn_64,pn_65,pn_66,pn_67,0x1000000000000000000000041000001040,0x0,0x1000000000000000000000041000001040⟩,⟨4296032516,pn_68,pn_69,pn_70,pn_71,0x1040040041040000040000040040000,0x0,0x1040040041040000040000040040000⟩,⟨8592065032,pn_72,pn_73,pn_74,pn_75,0x1040001041041000041000041000000000,0x0,0x1040001041041000041000041000000000⟩,⟨17184130064,pn_76,pn_77,pn_78,pn_79,0x0,0x0,0x0⟩,⟨34368260128,pn_80,pn_81,pn_82,pn_83,0x41041001000001041001000001000000,0x0,0x41041001000001041001000001000000⟩]
abbrev f180 := fnN true 65514495869 4304913460 61209582409 m180 g180
abbrev ex180 := expand_refute true 65514495869 4304913460 61209582409 m180 g180
def r180 := cachedRoots w180 b180 [495,503,507,509,510,511,751,759,763,765,766,767,879,887,891,893,894,895,943,951,955,957,958,959,975,983,987,989,990,991,1007,1015,1019,1021,1022,1023]
lemma rc180 : r180 = rsN m180 g180 b180 10 w180 := by decide +kernel
lemma c180 : chkN 65514495869 4304913460 61209582409 m180 g180 b180 10 l180 w180 = true := by decide +kernel
lemma q47: Q (T r180 4) (f180 10) := by decide +kernel
def q49: List St := E (S r180 4 1) true 65514495869 m180 g180 9
lemma q50: Q (T q49 12) (f180 9) := by decide +kernel
lemma q51: Q (D q49 12) (f180 9) := by decide +kernel
lemma q52: Q q49 (f180 9) := qa 12 q50 q51
lemma q48: Q (S r180 4 1) (f180 10) := ex180 7 (S r180 4 1) (by decide +kernel) q52
lemma q53: Q (S r180 5 7) (f180 10) := by decide +kernel
def q55: List St := E (S r180 12 1) true 65514495869 m180 g180 9
lemma q56: Q (T q55 7) (f180 9) := by decide +kernel
def q58: List St := E (S q55 7 1) true 65514495869 m180 g180 8
lemma q59: Q (T q58 10) (f180 8) := by decide +kernel
lemma q60: Q (D q58 10) (f180 8) := by decide +kernel
lemma q61: Q q58 (f180 8) := qa 10 q59 q60
lemma q57: Q (S q55 7 1) (f180 9) := ex180 6 (S q55 7 1) (by decide +kernel) q61
lemma q62: Q (D q55 8) (f180 9) := by decide +kernel
lemma q63: Q q55 (f180 9) := qa 7 q56 (qb 7 1 q57 q62)
lemma q54: Q (S r180 12 1) (f180 10) := ex180 7 (S r180 12 1) (by decide +kernel) q63
lemma q64: Q (S r180 13 6) (f180 10) := by decide +kernel
lemma q65: Q (S r180 19 6) (f180 10) := by decide +kernel
lemma q66: Q (S r180 25 10) (f180 10) := by decide +kernel
lemma q67: Q (D r180 35) (f180 10) := by decide +kernel
lemma q68: Q r180 (f180 10) := qa 4 q47 (qb 4 1 q48 (qb 5 7 q53 (qb 12 1 q54 (qb 13 6 q64 (qb 19 6 q65 (qb 25 10 q66 q67))))))
lemma s180 : SubR 65514495869 10 := pSub c180 (ball_cons s165 (ball_cons s171 (ball_cons s138 (ball_cons s140 (ball_cons s39 (ball_cons s40 (ball_cons s91 (ball_cons s97 (ball_cons s43 (ball_cons s44 (ball_cons s88 (ball_cons s93 (ball_cons s32 (ball_cons s36 (ball_cons s89 (ball_cons s96 (ball_cons s2 (ball_cons s5 (ball_cons s11 (ball_cons s8 (ball_cons s12 (ball_cons s28 (ball_cons s30 ball_nil))))))))))))))))))))))) (rootChecked rc180 q68)
def l181 : List (ℕ × ℕ) := [(67612184510,10),(65431146300,9),(58888252854,9),(66572251070,9),(1040445374,9),(57982283190,8),(32212379550,8),(973319866,8),(704817834,7),(40802347430,7),(637692326,7),(23622411670,7)]
def g181 : ℕ := 0x820820820820820820
def b181 : ℕ := 0x8e38e38a28a1861860
def m181 : ℕ := Nat.sub (Nat.shiftLeft 1 150) 1
def w181 : List W := mkIw 67612438462 4798538932 l181
abbrev f181 := fnN true 67612438462 4798538932 62813899530 m181 g181
abbrev r181 := rsN m181 g181 b181 10 w181
lemma c181 : chkN 67612438462 4798538932 62813899530 m181 g181 b181 10 l181 w181 = true := by decide +kernel
lemma q69: Q (T r181 5) (f181 10) := by decide +kernel
lemma q70: Q (D r181 5) (f181 10) := by decide +kernel
lemma q71: Q r181 (f181 10) := qa 5 q69 q70
lemma s181 : SubR 67612438462 10 := pSub c181 (ball_cons s172 (ball_cons s145 (ball_cons s173 (ball_cons s161 (ball_cons s152 (ball_cons s133 (ball_cons s131 (ball_cons s113 (ball_cons s53 (ball_cons s86 (ball_cons s52 (ball_cons s85 ball_nil)))))))))))) q71
def l182 : List (ℕ × ℕ) := [(937390135,10),(55630049331,10),(59070443575,9),(57811402805,8),(58902183990,8),(42540625920,8),(57811619840,8),(6123543,7),(391905303,7)]
def g182 : ℕ := 0x20820820820820
def b182 : ℕ := 0x238e28a28a1820
def m182 : ℕ := Nat.sub (Nat.shiftLeft 1 154) 1
def w182 : List W := mkIw 59993190455 4673986612 l182
abbrev f182 := fnN true 59993190455 4673986612 55319203843 m182 g182
abbrev r182 := rsN m182 g182 b182 10 w182
lemma c182 : chkN 59993190455 4673986612 55319203843 m182 g182 b182 10 l182 w182 = true := by decide +kernel
lemma q72: Q r182 (f182 10) := by decide +kernel
lemma s182 : SubR 59993190455 10 := pSub c182 (ball_cons s155 (ball_cons s176 (ball_cons s164 (ball_cons s146 (ball_cons s147 (ball_cons s148 (ball_cons s149 (ball_cons s38 (ball_cons s54 ball_nil))))))))) q72
lemma s183 : SubR 66537902141 10 :=
  permSubRefuteBy [(31,33),(25,27),(19,21),(13,15),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
def l184 : List (ℕ × ℕ) := [(801045440,10),(732871360,9),(49085340480,9),(42540625920,8),(40812308864,7),(7518056896,7),(732695232,7),(37590284480,7),(44722196480,7),(2929344,6),(187433664,6),(715655808,6),(7518028224,6),(40812153216,6)]
def g184 : ℕ := 0x820820820820820820820
def b184 : ℕ := 0x9249249238e38e38a1860
def m184 : ℕ := Nat.sub (Nat.shiftLeft 1 156) 1
def w184 : List W := [⟨3008,0x1fff,pn_84,0x1ff0,pn_85,0x1000000040000,0x0,0x1000000040000⟩,⟨192512,pn_86,pn_87,pn_88,pn_89,0x41041000001000000000,0x0,0x41041000001000000000⟩,⟨12320768,pn_90,pn_91,pn_92,pn_93,0x0,0x0,0x0⟩,⟨788529152,pn_56,pn_57,pn_58,pn_59,0x41000040040041000000,0x0,0x41000040040041000000⟩,⟨50465865728,pn_60,pn_61,pn_62,pn_63,0x41040001000000041,0x0,0x41040001000000041⟩,⟨1090785344,pn_72,pn_94,pn_95,pn_96,0x40040000000001000000,0x0,0x40040000000001000000⟩,⟨2181570688,pn_97,pn_98,pn_99,pn_100,0x1000000001000,0x0,0x1000000001000⟩,⟨4363141376,pn_101,pn_102,pn_103,pn_104,0x41041041000000040,0x0,0x41041041000000040⟩,⟨8726282752,pn_105,pn_106,pn_107,pn_108,0x41000000040041040000,0x0,0x41000000040041040000⟩,⟨34905131008,pn_109,pn_110,pn_111,pn_112,0x1001040000040000000,0x0,0x1001040000040000000⟩]
abbrev f184 := fnN true 51266911168 4539736192 46727174976 m184 g184
abbrev ex184 := expand_refute true 51266911168 4539736192 46727174976 m184 g184
def r184 := cachedRoots w184 b184 [495,751,879,943,975,1007]
lemma rc184 : r184 = rsN m184 g184 b184 10 w184 := by decide +kernel
lemma c184 : chkN 51266911168 4539736192 46727174976 m184 g184 b184 10 l184 w184 = true := by decide +kernel
lemma q73: Q (T r184 1) (f184 10) := by decide +kernel
def q75: List St := E (S r184 1 1) true 51266911168 m184 g184 9
lemma q76: Q (T q75 5) (f184 9) := by decide +kernel
lemma q77: Q (S q75 5 13) (f184 9) := by decide +kernel
lemma q78: Q (D q75 18) (f184 9) := by decide +kernel
lemma q79: Q q75 (f184 9) := qa 5 q76 (qb 5 13 q77 q78)
lemma q74: Q (S r184 1 1) (f184 10) := ex184 7 (S r184 1 1) (by decide +kernel) q79
lemma q80: Q (D r184 2) (f184 10) := by decide +kernel
lemma q81: Q r184 (f184 10) := qa 1 q73 (qb 1 1 q74 q80)
lemma s184 : SubR 51266911168 10 := pSub c184 (ball_cons s156 (ball_cons s124 (ball_cons s178 (ball_cons s148 (ball_cons s95 (ball_cons s92 (ball_cons s64 (ball_cons s94 (ball_cons s100 (ball_cons s10 (ball_cons s19 (ball_cons s22 (ball_cons s27 (ball_cons s29 ball_nil)))))))))))))) (rootChecked rc184 q81)
lemma s185 : SubR 66537905984 10 :=
  permSubRefuteBy [(31,34),(25,28),(19,22),(13,16),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s184
def l186 : List (ℕ × ℕ) := [(664697319,10),(664537575,9),(42540625920,8),(41876093415,8),(37590284480,7),(38177484800,7),(9177315,6),(596377635,6),(40802191782,6),(7518028224,6),(40812153216,6)]
def g186 : ℕ := 0x20820820820820820
def b186 : ℕ := 0x249249248e38a2860
def m186 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w186 : List W := mkIw 42540628455 4405485732 l186
abbrev f186 := fnN true 42540628455 4405485732 38135142723 m186 g186
abbrev r186 := rsN m186 g186 b186 10 w186
lemma c186 : chkN 42540628455 4405485732 38135142723 m186 g186 b186 10 l186 w186 = true := by decide +kernel
lemma q82: Q r186 (f186 10) := by decide +kernel
lemma s186 : SubR 42540628455 10 := pSub c186 (ball_cons s157 (ball_cons s116 (ball_cons s148 (ball_cons s132 (ball_cons s94 (ball_cons s99 (ball_cons s4 (ball_cons s15 (ball_cons s26 (ball_cons s27 (ball_cons s29 ball_nil))))))))))) q82
def l187 : List (ℕ × ℕ) := [(42540628455,11),(59993190455,11),(66537902141,11),(51266911168,11),(66537905984,11),(63366479611,11),(65514495869,11),(67612438462,11),(24702186967,10),(25087968727,10),(57996438966,10),(8255455,10),(528222175,10),(800852975,10),(988524218,10),(54774414579,10),(55630049331,10),(62174761017,10),(65446874940,10),(920128950,9),(6125015,9),(13581555,9),(391906775,9),(971477049,9),(971247225,9),(24702092759,9),(664537575,9),(988286650,9),(732871360,9),(971480640,9),(57996217782,9),(65431146300,9),(13372659,8),(869007411,8),(971243577,8),(58888252854,9)]
def g187 : ℕ := 0x820820820820820820820820820820820820820820820820820820
def b187 : ℕ := 0x9259659249249249249249249238e38e38e38e38e38a28a28a28a2
def m187 : ℕ := Nat.sub (Nat.shiftLeft 1 324) 1
def w187 : List W := [⟨63,0x3fffffffffffff,pn_113,0x3fff8fffe3fff8,pn_114,0x41000000000000000000000000000000000001040000,0x0,0x41000000000000000000000000000000000001040000⟩,⟨4032,pn_115,pn_116,pn_117,pn_118,0x1040000000000000040000000041000000000000000000001040,0x0,0x1040000000000000040000000041000000000000000000001040⟩,⟨258048,pn_119,pn_120,pn_121,pn_122,0x1041041000041041001000041000000041000040000000000000,0x0,0x1041041000041041001000041000000041000040000000000000⟩,⟨16515072,pn_123,pn_124,pn_125,pn_126,0x40000040000000000000000000000000000000000040000000000,0x0,0x40000040000000000000000000000000000000000040000000000⟩,⟨1056964608,pn_127,pn_128,pn_129,pn_130,0x1001000000040000041000000040000041001001040000000,0x0,0x1001000000040000041000000040000041001001040000000⟩,⟨67645734912,pn_131,pn_132,pn_133,pn_134,0x1041000041041001041041040000001041040000000000000000,0x0,0x1041000041041001041041040000001041040000000000000000⟩,⟨1090785345,pn_135,pn_136,pn_137,pn_138,0x40000041000040000000000041000001000001000040000000000,0x0,0x40000041000040000000000041000001000001000040000000000⟩,⟨2181570690,pn_139,pn_140,pn_141,pn_142,0x1000040040000001040000001040000000000000001001001000,0x0,0x1000040040000001040000001040000000000000001001001000⟩,⟨4363141380,pn_143,pn_144,pn_145,pn_146,0x1041000041040001040040000041041000000000000040000000,0x0,0x1041000041040001040040000041041000000000000040000000⟩,⟨8726282760,pn_147,pn_148,pn_149,pn_150,0x40041001000001040001041040001040000001041000000000041,0x0,0x40041001000001040001041040001040000001041000000000041⟩,⟨17452565520,pn_151,pn_152,pn_153,pn_154,0x1001000000000000000000040000000000000040001,0x0,0x1001000000000000000000040000000000000040001⟩,⟨34905131040,pn_155,pn_156,pn_157,pn_158,0x40001001000000000001040041000000000000,0x0,0x40001001000000000001040041000000000000⟩]
abbrev f187 := fnN true 68719476735 4808238260 63911238475 m187 g187
abbrev ex187 := expand_refute true 68719476735 4808238260 63911238475 m187 g187
def r187 := cachedRoots w187 b187 [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
lemma rc187 : r187 = rsN m187 g187 b187 13 w187 := by decide +kernel
lemma c187 : chkN 68719476735 4808238260 63911238475 m187 g187 b187 13 l187 w187 = true := by decide +kernel
def q84: List St := E (T r187 1) true 68719476735 m187 g187 12
lemma q85: Q (T q84 1) (f187 12) := by decide +kernel
def q87: List St := E (S q84 1 1) true 68719476735 m187 g187 11
lemma q88: Q (T q87 6) (f187 11) := by decide +kernel
lemma q89: Q (D q87 6) (f187 11) := by decide +kernel
lemma q90: Q q87 (f187 11) := qa 6 q88 q89
lemma q86: Q (S q84 1 1) (f187 12) := ex187 9 (S q84 1 1) (by decide +kernel) q90
lemma q91: Q (D q84 2) (f187 12) := by decide +kernel
lemma q92: Q q84 (f187 12) := qa 1 q85 (qb 1 1 q86 q91)
lemma q83: Q (T r187 1) (f187 13) := ex187 10 (T r187 1) (by decide +kernel) q92
def q94: List St := E (S r187 1 1) true 68719476735 m187 g187 12
lemma q95: Q (T q94 7) (f187 12) := by decide +kernel
lemma q96: Q (D q94 7) (f187 12) := by decide +kernel
lemma q97: Q q94 (f187 12) := qa 7 q95 q96
lemma q93: Q (S r187 1 1) (f187 13) := ex187 10 (S r187 1 1) (by decide +kernel) q97
lemma q98: Q (S r187 2 3) (f187 13) := by decide +kernel
def q100: List St := E (S r187 5 1) true 68719476735 m187 g187 12
lemma q101: Q (T q100 4) (f187 12) := by decide +kernel
lemma q102: Q (D q100 4) (f187 12) := by decide +kernel
lemma q103: Q q100 (f187 12) := qa 4 q101 q102
lemma q99: Q (S r187 5 1) (f187 13) := ex187 10 (S r187 5 1) (by decide +kernel) q103
lemma q104: Q (S r187 6 1) (f187 13) := by decide +kernel
lemma q105: Q (S r187 7 2) (f187 13) := by decide +kernel
lemma q106: Q (S r187 9 3) (f187 13) := by decide +kernel
lemma q107: Q (S r187 12 2) (f187 13) := by decide +kernel
def q109: List St := E (S r187 14 1) true 68719476735 m187 g187 12
def q111: List St := E (T q109 1) true 68719476735 m187 g187 11
lemma q112: Q (T q111 6) (f187 11) := by decide +kernel
lemma q113: Q (D q111 6) (f187 11) := by decide +kernel
lemma q114: Q q111 (f187 11) := qa 6 q112 q113
lemma q110: Q (T q109 1) (f187 12) := ex187 9 (T q109 1) (by decide +kernel) q114
def q116: List St := E (S q109 1 1) true 68719476735 m187 g187 11
lemma q117: Q (T q116 1) (f187 11) := by decide +kernel
lemma q118: Q (S q116 1 2) (f187 11) := by decide +kernel
lemma q119: Q (D q116 3) (f187 11) := by decide +kernel
lemma q120: Q q116 (f187 11) := qa 1 q117 (qb 1 2 q118 q119)
lemma q115: Q (S q109 1 1) (f187 12) := ex187 9 (S q109 1 1) (by decide +kernel) q120
def q122: List St := E (S q109 2 1) true 68719476735 m187 g187 11
def q124: List St := E (T q122 1) true 68719476735 m187 g187 10
lemma q125: Q (T q124 12) (f187 10) := by decide +kernel
lemma q126: Q (D q124 12) (f187 10) := by decide +kernel
lemma q127: Q q124 (f187 10) := qa 12 q125 q126
lemma q123: Q (T q122 1) (f187 11) := ex187 8 (T q122 1) (by decide +kernel) q127
def q129: List St := E (S q122 1 1) true 68719476735 m187 g187 10
lemma q130: Q (T q129 12) (f187 10) := by decide +kernel
lemma q131: Q (D q129 12) (f187 10) := by decide +kernel
lemma q132: Q q129 (f187 10) := qa 12 q130 q131
lemma q128: Q (S q122 1 1) (f187 11) := ex187 8 (S q122 1 1) (by decide +kernel) q132
def q134: List St := E (S q122 2 1) true 68719476735 m187 g187 10
lemma q135: Q (T q134 7) (f187 10) := by decide +kernel
lemma q136: Q (S q134 7 5) (f187 10) := by decide +kernel
lemma q137: Q (D q134 12) (f187 10) := by decide +kernel
lemma q138: Q q134 (f187 10) := qa 7 q135 (qb 7 5 q136 q137)
lemma q133: Q (S q122 2 1) (f187 11) := ex187 8 (S q122 2 1) (by decide +kernel) q138
def q140: List St := E (S q122 3 1) true 68719476735 m187 g187 10
lemma q141: Q (T q140 12) (f187 10) := by decide +kernel
lemma q142: Q (D q140 12) (f187 10) := by decide +kernel
lemma q143: Q q140 (f187 10) := qa 12 q141 q142
lemma q139: Q (S q122 3 1) (f187 11) := ex187 8 (S q122 3 1) (by decide +kernel) q143
lemma q144: Q (S q122 4 2) (f187 11) := by decide +kernel
lemma q145: Q (S q122 6 1) (f187 11) := by decide +kernel
def q147: List St := E (S q122 7 1) true 68719476735 m187 g187 10
lemma q148: Q (T q147 2) (f187 10) := by decide +kernel
lemma q149: Q (S q147 2 1) (f187 10) := by decide +kernel
lemma q150: Q (S q147 3 7) (f187 10) := by decide +kernel
lemma q151: Q (S q147 10 2) (f187 10) := by decide +kernel
lemma q152: Q (D q147 12) (f187 10) := by decide +kernel
lemma q153: Q q147 (f187 10) := qa 2 q148 (qb 2 1 q149 (qb 3 7 q150 (qb 10 2 q151 q152)))
lemma q146: Q (S q122 7 1) (f187 11) := ex187 8 (S q122 7 1) (by decide +kernel) q153
def q155: List St := E (S q122 8 1) true 68719476735 m187 g187 10
lemma q156: Q (T q155 4) (f187 10) := by decide +kernel
lemma q157: Q (S q155 4 1) (f187 10) := by decide +kernel
lemma q158: Q (D q155 5) (f187 10) := by decide +kernel
lemma q159: Q q155 (f187 10) := qa 4 q156 (qb 4 1 q157 q158)
lemma q154: Q (S q122 8 1) (f187 11) := ex187 8 (S q122 8 1) (by decide +kernel) q159
def q161: List St := E (S q122 9 1) true 68719476735 m187 g187 10
lemma q162: Q (T q161 5) (f187 10) := by decide +kernel
lemma q163: Q (S q161 5 2) (f187 10) := by decide +kernel
lemma q164: Q (D q161 7) (f187 10) := by decide +kernel
lemma q165: Q q161 (f187 10) := qa 5 q162 (qb 5 2 q163 q164)
lemma q160: Q (S q122 9 1) (f187 11) := ex187 8 (S q122 9 1) (by decide +kernel) q165
def q167: List St := E (S q122 10 1) true 68719476735 m187 g187 10
lemma q168: Q (T q167 5) (f187 10) := by decide +kernel
lemma q169: Q (D q167 5) (f187 10) := by decide +kernel
lemma q170: Q q167 (f187 10) := qa 5 q168 q169
lemma q166: Q (S q122 10 1) (f187 11) := ex187 8 (S q122 10 1) (by decide +kernel) q170
lemma q171: Q (D q122 11) (f187 11) := by decide +kernel
lemma q172: Q q122 (f187 11) := qa 1 q123 (qb 1 1 q128 (qb 2 1 q133 (qb 3 1 q139 (qb 4 2 q144 (qb 6 1 q145 (qb 7 1 q146 (qb 8 1 q154 (qb 9 1 q160 (qb 10 1 q166 q171)))))))))
lemma q121: Q (S q109 2 1) (f187 12) := ex187 9 (S q109 2 1) (by decide +kernel) q172
def q174: List St := E (S q109 3 1) true 68719476735 m187 g187 11
lemma q175: Q (T q174 1) (f187 11) := by decide +kernel
def q177: List St := E (S q174 1 1) true 68719476735 m187 g187 10
lemma q178: Q (T q177 5) (f187 10) := by decide +kernel
def q180: List St := E (D q177 5) true 68719476735 m187 g187 9
lemma q181: Q (T q180 2) (f187 9) := by decide +kernel
lemma q182: Q (D q180 2) (f187 9) := by decide +kernel
lemma q183: Q q180 (f187 9) := qa 2 q181 q182
lemma q179: Q (D q177 5) (f187 10) := ex187 7 (D q177 5) (by decide +kernel) q183
lemma q184: Q q177 (f187 10) := qa 5 q178 q179
lemma q176: Q (S q174 1 1) (f187 11) := ex187 8 (S q174 1 1) (by decide +kernel) q184
lemma q185: Q (D q174 2) (f187 11) := by decide +kernel
lemma q186: Q q174 (f187 11) := qa 1 q175 (qb 1 1 q176 q185)
lemma q173: Q (S q109 3 1) (f187 12) := ex187 9 (S q109 3 1) (by decide +kernel) q186
def q188: List St := E (S q109 4 1) true 68719476735 m187 g187 11
lemma q189: Q (T q188 2) (f187 11) := by decide +kernel
lemma q190: Q (S q188 2 3) (f187 11) := by decide +kernel
lemma q191: Q (D q188 5) (f187 11) := by decide +kernel
lemma q192: Q q188 (f187 11) := qa 2 q189 (qb 2 3 q190 q191)
lemma q187: Q (S q109 4 1) (f187 12) := ex187 9 (S q109 4 1) (by decide +kernel) q192
def q194: List St := E (S q109 5 1) true 68719476735 m187 g187 11
lemma q195: Q (T q194 1) (f187 11) := by decide +kernel
lemma q196: Q (S q194 1 3) (f187 11) := by decide +kernel
lemma q197: Q (S q194 4 4) (f187 11) := by decide +kernel
lemma q198: Q (S q194 8 2) (f187 11) := by decide +kernel
lemma q199: Q (D q194 10) (f187 11) := by decide +kernel
lemma q200: Q q194 (f187 11) := qa 1 q195 (qb 1 3 q196 (qb 4 4 q197 (qb 8 2 q198 q199)))
lemma q193: Q (S q109 5 1) (f187 12) := ex187 9 (S q109 5 1) (by decide +kernel) q200
def q202: List St := E (S q109 6 1) true 68719476735 m187 g187 11
lemma q203: Q (T q202 1) (f187 11) := by decide +kernel
lemma q204: Q (S q202 1 1) (f187 11) := by decide +kernel
lemma q205: Q (S q202 2 1) (f187 11) := by decide +kernel
lemma q206: Q (S q202 3 2) (f187 11) := by decide +kernel
lemma q207: Q (D q202 5) (f187 11) := by decide +kernel
lemma q208: Q q202 (f187 11) := qa 1 q203 (qb 1 1 q204 (qb 2 1 q205 (qb 3 2 q206 q207)))
lemma q201: Q (S q109 6 1) (f187 12) := ex187 9 (S q109 6 1) (by decide +kernel) q208
def q210: List St := E (S q109 7 1) true 68719476735 m187 g187 11
lemma q211: Q (T q210 2) (f187 11) := by decide +kernel
def q213: List St := E (S q210 2 1) true 68719476735 m187 g187 10
lemma q214: Q (T q213 3) (f187 10) := by decide +kernel
lemma q215: Q (S q213 3 5) (f187 10) := by decide +kernel
lemma q216: Q (D q213 8) (f187 10) := by decide +kernel
lemma q217: Q q213 (f187 10) := qa 3 q214 (qb 3 5 q215 q216)
lemma q212: Q (S q210 2 1) (f187 11) := ex187 8 (S q210 2 1) (by decide +kernel) q217
def q219: List St := E (S q210 3 1) true 68719476735 m187 g187 10
lemma q220: Q (T q219 5) (f187 10) := by decide +kernel
lemma q221: Q (D q219 5) (f187 10) := by decide +kernel
lemma q222: Q q219 (f187 10) := qa 5 q220 q221
lemma q218: Q (S q210 3 1) (f187 11) := ex187 8 (S q210 3 1) (by decide +kernel) q222
lemma q223: Q (S q210 4 3) (f187 11) := by decide +kernel
lemma q224: Q (D q210 7) (f187 11) := by decide +kernel
lemma q225: Q q210 (f187 11) := qa 2 q211 (qb 2 1 q212 (qb 3 1 q218 (qb 4 3 q223 q224)))
lemma q209: Q (S q109 7 1) (f187 12) := ex187 9 (S q109 7 1) (by decide +kernel) q225
def q227: List St := E (S q109 8 1) true 68719476735 m187 g187 11
lemma q228: Q (T q227 3) (f187 11) := by decide +kernel
lemma q229: Q (S q227 3 1) (f187 11) := by decide +kernel
lemma q230: Q (D q227 4) (f187 11) := by decide +kernel
lemma q231: Q q227 (f187 11) := qa 3 q228 (qb 3 1 q229 q230)
lemma q226: Q (S q109 8 1) (f187 12) := ex187 9 (S q109 8 1) (by decide +kernel) q231
lemma q232: Q (S q109 9 1) (f187 12) := by decide +kernel
def q234: List St := E (S q109 10 1) true 68719476735 m187 g187 11
lemma q235: Q (T q234 1) (f187 11) := by decide +kernel
lemma q236: Q (D q234 1) (f187 11) := by decide +kernel
lemma q237: Q q234 (f187 11) := qa 1 q235 q236
lemma q233: Q (S q109 10 1) (f187 12) := ex187 9 (S q109 10 1) (by decide +kernel) q237
lemma q238: Q (D q109 11) (f187 12) := by decide +kernel
lemma q239: Q q109 (f187 12) := qa 1 q110 (qb 1 1 q115 (qb 2 1 q121 (qb 3 1 q173 (qb 4 1 q187 (qb 5 1 q193 (qb 6 1 q201 (qb 7 1 q209 (qb 8 1 q226 (qb 9 1 q232 (qb 10 1 q233 q238))))))))))
lemma q108: Q (S r187 14 1) (f187 13) := ex187 10 (S r187 14 1) (by decide +kernel) q239
def q241: List St := E (S r187 15 1) true 68719476735 m187 g187 12
lemma q242: Q (T q241 2) (f187 12) := by decide +kernel
lemma q243: Q (D q241 2) (f187 12) := by decide +kernel
lemma q244: Q q241 (f187 12) := qa 2 q242 q243
lemma q240: Q (S r187 15 1) (f187 13) := ex187 10 (S r187 15 1) (by decide +kernel) q244
lemma q245: Q (S r187 16 2) (f187 13) := by decide +kernel
lemma q246: Q (S r187 18 1) (f187 13) := by decide +kernel
def q248: List St := E (S r187 19 1) true 68719476735 m187 g187 12
def q250: List St := E (T q248 1) true 68719476735 m187 g187 11
lemma q251: Q (T q250 2) (f187 11) := by decide +kernel
lemma q252: Q (D q250 2) (f187 11) := by decide +kernel
lemma q253: Q q250 (f187 11) := qa 2 q251 q252
lemma q249: Q (T q248 1) (f187 12) := ex187 9 (T q248 1) (by decide +kernel) q253
lemma q254: Q (D q248 1) (f187 12) := by decide +kernel
lemma q255: Q q248 (f187 12) := qa 1 q249 q254
lemma q247: Q (S r187 19 1) (f187 13) := ex187 10 (S r187 19 1) (by decide +kernel) q255
def q257: List St := E (S r187 20 1) true 68719476735 m187 g187 12
lemma q258: Q (T q257 2) (f187 12) := by decide +kernel
lemma q259: Q (S q257 2 3) (f187 12) := by decide +kernel
lemma q260: Q (D q257 5) (f187 12) := by decide +kernel
lemma q261: Q q257 (f187 12) := qa 2 q258 (qb 2 3 q259 q260)
lemma q256: Q (S r187 20 1) (f187 13) := ex187 10 (S r187 20 1) (by decide +kernel) q261
lemma q262: Q (S r187 21 1) (f187 13) := by decide +kernel
lemma q263: Q (S r187 22 2) (f187 13) := by decide +kernel
def q265: List St := E (S r187 24 1) true 68719476735 m187 g187 12
lemma q266: Q (T q265 2) (f187 12) := by decide +kernel
def q268: List St := E (S q265 2 1) true 68719476735 m187 g187 11
lemma q269: Q (T q268 6) (f187 11) := by decide +kernel
lemma q270: Q (D q268 6) (f187 11) := by decide +kernel
lemma q271: Q q268 (f187 11) := qa 6 q269 q270
lemma q267: Q (S q265 2 1) (f187 12) := ex187 9 (S q265 2 1) (by decide +kernel) q271
lemma q272: Q (D q265 3) (f187 12) := by decide +kernel
lemma q273: Q q265 (f187 12) := qa 2 q266 (qb 2 1 q267 q272)
lemma q264: Q (S r187 24 1) (f187 13) := ex187 10 (S r187 24 1) (by decide +kernel) q273
lemma q274: Q (S r187 25 1) (f187 13) := by decide +kernel
def q276: List St := E (S r187 26 1) true 68719476735 m187 g187 12
lemma q277: Q (T q276 5) (f187 12) := by decide +kernel
lemma q278: Q (D q276 5) (f187 12) := by decide +kernel
lemma q279: Q q276 (f187 12) := qa 5 q277 q278
lemma q275: Q (S r187 26 1) (f187 13) := ex187 10 (S r187 26 1) (by decide +kernel) q279
def q281: List St := E (S r187 27 1) true 68719476735 m187 g187 12
lemma q282: Q (T q281 13) (f187 12) := by decide +kernel
lemma q283: Q (D q281 13) (f187 12) := by decide +kernel
lemma q284: Q q281 (f187 12) := qa 13 q282 q283
lemma q280: Q (S r187 27 1) (f187 13) := ex187 10 (S r187 27 1) (by decide +kernel) q284
def q286: List St := E (S r187 28 1) true 68719476735 m187 g187 12
lemma q287: Q (T q286 2) (f187 12) := by decide +kernel
def q289: List St := E (S q286 2 1) true 68719476735 m187 g187 11
lemma q290: Q (T q289 7) (f187 11) := by decide +kernel
lemma q291: Q (D q289 7) (f187 11) := by decide +kernel
lemma q292: Q q289 (f187 11) := qa 7 q290 q291
lemma q288: Q (S q286 2 1) (f187 12) := ex187 9 (S q286 2 1) (by decide +kernel) q292
lemma q293: Q (D q286 3) (f187 12) := by decide +kernel
lemma q294: Q q286 (f187 12) := qa 2 q287 (qb 2 1 q288 q293)
lemma q285: Q (S r187 28 1) (f187 13) := ex187 10 (S r187 28 1) (by decide +kernel) q294
lemma q295: Q (S r187 29 2) (f187 13) := by decide +kernel
lemma q296: Q (S r187 31 1) (f187 13) := by decide +kernel
def q298: List St := E (S r187 32 1) true 68719476735 m187 g187 12
lemma q299: Q (T q298 4) (f187 12) := by decide +kernel
lemma q300: Q (D q298 4) (f187 12) := by decide +kernel
lemma q301: Q q298 (f187 12) := qa 4 q299 q300
lemma q297: Q (S r187 32 1) (f187 13) := ex187 10 (S r187 32 1) (by decide +kernel) q301
lemma q302: Q (S r187 33 1) (f187 13) := by decide +kernel
def q304: List St := E (S r187 34 1) true 68719476735 m187 g187 12
lemma q305: Q (T q304 9) (f187 12) := by decide +kernel
lemma q306: Q (D q304 9) (f187 12) := by decide +kernel
lemma q307: Q q304 (f187 12) := qa 9 q305 q306
lemma q303: Q (S r187 34 1) (f187 13) := ex187 10 (S r187 34 1) (by decide +kernel) q307
def q309: List St := E (S r187 35 1) true 68719476735 m187 g187 12
lemma q310: Q (T q309 3) (f187 12) := by decide +kernel
lemma q311: Q (S q309 3 4) (f187 12) := by decide +kernel
lemma q312: Q (D q309 7) (f187 12) := by decide +kernel
lemma q313: Q q309 (f187 12) := qa 3 q310 (qb 3 4 q311 q312)
lemma q308: Q (S r187 35 1) (f187 13) := ex187 10 (S r187 35 1) (by decide +kernel) q313
def q315: List St := E (S r187 36 1) true 68719476735 m187 g187 12
lemma q316: Q (T q315 5) (f187 12) := by decide +kernel
lemma q317: Q (D q315 5) (f187 12) := by decide +kernel
lemma q318: Q q315 (f187 12) := qa 5 q316 q317
lemma q314: Q (S r187 36 1) (f187 13) := ex187 10 (S r187 36 1) (by decide +kernel) q318
lemma q319: Q (S r187 37 2) (f187 13) := by decide +kernel
def q321: List St := E (S r187 39 1) true 68719476735 m187 g187 12
lemma q322: Q (T q321 3) (f187 12) := by decide +kernel
lemma q323: Q (D q321 3) (f187 12) := by decide +kernel
lemma q324: Q q321 (f187 12) := qa 3 q322 q323
lemma q320: Q (S r187 39 1) (f187 13) := ex187 10 (S r187 39 1) (by decide +kernel) q324
def q326: List St := E (S r187 40 1) true 68719476735 m187 g187 12
lemma q327: Q (T q326 6) (f187 12) := by decide +kernel
lemma q328: Q (D q326 6) (f187 12) := by decide +kernel
lemma q329: Q q326 (f187 12) := qa 6 q327 q328
lemma q325: Q (S r187 40 1) (f187 13) := ex187 10 (S r187 40 1) (by decide +kernel) q329
def q331: List St := E (S r187 41 1) true 68719476735 m187 g187 12
lemma q332: Q (T q331 10) (f187 12) := by decide +kernel
lemma q333: Q (D q331 10) (f187 12) := by decide +kernel
lemma q334: Q q331 (f187 12) := qa 10 q332 q333
lemma q330: Q (S r187 41 1) (f187 13) := ex187 10 (S r187 41 1) (by decide +kernel) q334
def q336: List St := E (S r187 42 1) true 68719476735 m187 g187 12
lemma q337: Q (T q336 4) (f187 12) := by decide +kernel
def q339: List St := E (S q336 4 1) true 68719476735 m187 g187 11
lemma q340: Q (T q339 1) (f187 11) := by decide +kernel
def q342: List St := E (S q339 1 1) true 68719476735 m187 g187 10
lemma q343: Q (T q342 2) (f187 10) := by decide +kernel
lemma q344: Q (S q342 2 2) (f187 10) := by decide +kernel
lemma q345: Q (S q342 4 10) (f187 10) := by decide +kernel
lemma q346: Q (D q342 14) (f187 10) := by decide +kernel
lemma q347: Q q342 (f187 10) := qa 2 q343 (qb 2 2 q344 (qb 4 10 q345 q346))
lemma q341: Q (S q339 1 1) (f187 11) := ex187 8 (S q339 1 1) (by decide +kernel) q347
def q349: List St := E (S q339 2 1) true 68719476735 m187 g187 10
lemma q350: Q (T q349 11) (f187 10) := by decide +kernel
lemma q351: Q (D q349 11) (f187 10) := by decide +kernel
lemma q352: Q q349 (f187 10) := qa 11 q350 q351
lemma q348: Q (S q339 2 1) (f187 11) := ex187 8 (S q339 2 1) (by decide +kernel) q352
def q354: List St := E (S q339 3 1) true 68719476735 m187 g187 10
lemma q355: Q (T q354 3) (f187 10) := by decide +kernel
lemma q356: Q (D q354 3) (f187 10) := by decide +kernel
lemma q357: Q q354 (f187 10) := qa 3 q355 q356
lemma q353: Q (S q339 3 1) (f187 11) := ex187 8 (S q339 3 1) (by decide +kernel) q357
lemma q358: Q (S q339 4 4) (f187 11) := by decide +kernel
def q360: List St := E (S q339 8 1) true 68719476735 m187 g187 10
lemma q361: Q (T q360 1) (f187 10) := by decide +kernel
lemma q362: Q (S q360 1 1) (f187 10) := by decide +kernel
lemma q363: Q (S q360 2 1) (f187 10) := by decide +kernel
lemma q364: Q (S q360 3 7) (f187 10) := by decide +kernel
lemma q365: Q (S q360 10 3) (f187 10) := by decide +kernel
lemma q366: Q (D q360 13) (f187 10) := by decide +kernel
lemma q367: Q q360 (f187 10) := qa 1 q361 (qb 1 1 q362 (qb 2 1 q363 (qb 3 7 q364 (qb 10 3 q365 q366))))
lemma q359: Q (S q339 8 1) (f187 11) := ex187 8 (S q339 8 1) (by decide +kernel) q367
def q369: List St := E (S q339 9 1) true 68719476735 m187 g187 10
lemma q370: Q (T q369 3) (f187 10) := by decide +kernel
lemma q371: Q (S q369 3 1) (f187 10) := by decide +kernel
def q373: List St := E (S q369 4 1) true 68719476735 m187 g187 9
lemma q374: Q (T q373 3) (f187 9) := by decide +kernel
lemma q375: Q (S q373 3 6) (f187 9) := by decide +kernel
lemma q376: Q (D q373 9) (f187 9) := by decide +kernel
lemma q377: Q q373 (f187 9) := qa 3 q374 (qb 3 6 q375 q376)
lemma q372: Q (S q369 4 1) (f187 10) := ex187 7 (S q369 4 1) (by decide +kernel) q377
lemma q378: Q (D q369 5) (f187 10) := by decide +kernel
lemma q379: Q q369 (f187 10) := qa 3 q370 (qb 3 1 q371 (qb 4 1 q372 q378))
lemma q368: Q (S q339 9 1) (f187 11) := ex187 8 (S q339 9 1) (by decide +kernel) q379
lemma q380: Q (D q339 10) (f187 11) := by decide +kernel
lemma q381: Q q339 (f187 11) := qa 1 q340 (qb 1 1 q341 (qb 2 1 q348 (qb 3 1 q353 (qb 4 4 q358 (qb 8 1 q359 (qb 9 1 q368 q380))))))
lemma q338: Q (S q336 4 1) (f187 12) := ex187 9 (S q336 4 1) (by decide +kernel) q381
lemma q382: Q (S q336 5 3) (f187 12) := by decide +kernel
lemma q383: Q (S q336 8 1) (f187 12) := by decide +kernel
lemma q384: Q (S q336 9 3) (f187 12) := by decide +kernel
lemma q385: Q (D q336 12) (f187 12) := by decide +kernel
lemma q386: Q q336 (f187 12) := qa 4 q337 (qb 4 1 q338 (qb 5 3 q382 (qb 8 1 q383 (qb 9 3 q384 q385))))
lemma q335: Q (S r187 42 1) (f187 13) := ex187 10 (S r187 42 1) (by decide +kernel) q386
def q388: List St := E (S r187 43 1) true 68719476735 m187 g187 12
lemma q389: Q (T q388 12) (f187 12) := by decide +kernel
lemma q390: Q (D q388 12) (f187 12) := by decide +kernel
lemma q391: Q q388 (f187 12) := qa 12 q389 q390
lemma q387: Q (S r187 43 1) (f187 13) := ex187 10 (S r187 43 1) (by decide +kernel) q391
lemma q392: Q (S r187 44 1) (f187 13) := by decide +kernel
def q394: List St := E (S r187 45 1) true 68719476735 m187 g187 12
lemma q395: Q (T q394 5) (f187 12) := by decide +kernel
lemma q396: Q (S q394 5 2) (f187 12) := by decide +kernel
lemma q397: Q (S q394 7 4) (f187 12) := by decide +kernel
lemma q398: Q (D q394 11) (f187 12) := by decide +kernel
lemma q399: Q q394 (f187 12) := qa 5 q395 (qb 5 2 q396 (qb 7 4 q397 q398))
lemma q393: Q (S r187 45 1) (f187 13) := ex187 10 (S r187 45 1) (by decide +kernel) q399
lemma q400: Q (S r187 46 1) (f187 13) := by decide +kernel
def q402: List St := E (S r187 47 1) true 68719476735 m187 g187 12
lemma q403: Q (T q402 8) (f187 12) := by decide +kernel
lemma q404: Q (D q402 8) (f187 12) := by decide +kernel
lemma q405: Q q402 (f187 12) := qa 8 q403 q404
lemma q401: Q (S r187 47 1) (f187 13) := ex187 10 (S r187 47 1) (by decide +kernel) q405
def q407: List St := E (D r187 48) true 68719476735 m187 g187 12
lemma q408: Q (T q407 6) (f187 12) := by decide +kernel
def q410: List St := E (S q407 6 1) true 68719476735 m187 g187 11
lemma q411: Q (T q410 11) (f187 11) := by decide +kernel
lemma q412: Q (D q410 11) (f187 11) := by decide +kernel
lemma q413: Q q410 (f187 11) := qa 11 q411 q412
lemma q409: Q (S q407 6 1) (f187 12) := ex187 9 (S q407 6 1) (by decide +kernel) q413
lemma q414: Q (S q407 7 14) (f187 12) := by decide +kernel
lemma q415: Q (D q407 21) (f187 12) := by decide +kernel
lemma q416: Q q407 (f187 12) := qa 6 q408 (qb 6 1 q409 (qb 7 14 q414 q415))
lemma q406: Q (D r187 48) (f187 13) := ex187 10 (D r187 48) (by decide +kernel) q416
lemma q417: Q r187 (f187 13) := qa 1 q83 (qb 1 1 q93 (qb 2 3 q98 (qb 5 1 q99 (qb 6 1 q104 (qb 7 2 q105 (qb 9 3 q106 (qb 12 2 q107 (qb 14 1 q108 (qb 15 1 q240 (qb 16 2 q245 (qb 18 1 q246 (qb 19 1 q247 (qb 20 1 q256 (qb 21 1 q262 (qb 22 2 q263 (qb 24 1 q264 (qb 25 1 q274 (qb 26 1 q275 (qb 27 1 q280 (qb 28 1 q285 (qb 29 2 q295 (qb 31 1 q296 (qb 32 1 q297 (qb 33 1 q302 (qb 34 1 q303 (qb 35 1 q308 (qb 36 1 q314 (qb 37 2 q319 (qb 39 1 q320 (qb 40 1 q325 (qb 41 1 q330 (qb 42 1 q335 (qb 43 1 q387 (qb 44 1 q392 (qb 45 1 q393 (qb 46 1 q400 (qb 47 1 q401 q406)))))))))))))))))))))))))))))))))))))
lemma main_refute : SubR CELL_FULL 13 := pSub c187 (ball_cons s186 (ball_cons s182 (ball_cons s183 (ball_cons s184 (ball_cons s185 (ball_cons s179 (ball_cons s180 (ball_cons s181 (ball_cons s166 (ball_cons s174 (ball_cons s169 (ball_cons s150 (ball_cons s153 (ball_cons s154 (ball_cons s158 (ball_cons s168 (ball_cons s176 (ball_cons s177 (ball_cons s175 (ball_cons s118 (ball_cons s101 (ball_cons s105 (ball_cons s115 (ball_cons s123 (ball_cons s119 (ball_cons s134 (ball_cons s116 (ball_cons s120 (ball_cons s124 (ball_cons s126 (ball_cons s137 (ball_cons s145 (ball_cons s34 (ball_cons s58 (ball_cons s61 (ball_cons s173 ball_nil)))))))))))))))))))))))))))))))))))) (rootChecked rc187 q417)
end Checks
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4808238260 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avMOf INP_ALL CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := buildT_mono_k (buildT_mono_t (to_buildM hCELL C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avMOf INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) (show C.gates.length ≤ 13 from hs)) (show C.gates.length ≤ 13 from hs)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end PEqualNP.Outside.V_meta_124758__k14_aux

namespace PEqualNP.Outside.V_meta_124758__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨.or, [1, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.or, [18, 10]⟩,
    ⟨.and, [19, 15]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.and, [13, 21]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.and, [18, 23]⟩,
    ⟨.or, [24, 22]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
lemma notBound : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide
end PEqualNP.Outside.V_meta_124758__k14.Wit

open PEqualNP.Outside.V_meta_124758__k14.Wit in
theorem PEqualNP.Outside.V_meta_124758__k14 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) C →
  14 ≤ C.size)
) := by
  refine ⟨⟨wit, legal, earlier, notBound, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124758__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
