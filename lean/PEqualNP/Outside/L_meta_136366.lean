import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

-- Search kernel adapted from PEqualNP.Outside.L_meta_1673 by Trey Kind, Apache License 2.0.
-- Ten-input bridge and checker adapted from PEqualNP.Outside.L_meta_136104 and pull request 164971 by koolkao.
-- RD114b emits limb-encoded tables, cut-pruned DAGs, and weighted pair-hash sharding.

namespace PEqualNP.Outside.L_meta_136366
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3) 64) 0xffffdffffefdffff) 64) 0xdfbf7efffff7efbf) 64) 0x7deffffefdfbffff) 64) 0xdf7fffefbeffffef) 64) 0x7df7dfbdf7df7ef7) 64) 0xbdefbbffffbf7eff) 64) 0xfff7dffffdfbf7ff) 64) 0xffbefbef7ddffffe) 64) 0xfffff7effffeffff) 64) 0xefbf7efbf7defbdd) 64) 0xf7befbbef7df77bb) 64) 0xdedf7bdeddb6fffa) 64) 0xaaaaaaaaaaab6d5b) 64) 0x7ffff55b56dab6db) 64) 0x6d6d56d6d6d6b5ad) 64) 0x556dffffd5b6adbf) 64) 0xfffb5b6bffffb6db) 64) 0x6aab6db555b6dfff) 64) 0xfd6b6b5b5adad6d6) 64) 0xb7ffff555b6db6db) 64) 0x5b5b5b5b5b5adaab) 64) 0x5b556b7ffff6db6a) 64) 0xaadb6db5b6db7fff) 64) 0xf5b55b6db6d6dadb) 64) 0x5b6b6d7ffff555b6) 64) 0xdffffdb6dffffd6d) 64) 0x6d6d6d7ffff7ffff) 64) 0x0
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x5) 64) 0x55555555555492a4) 64) 0x80000aa4a9254924) 64) 0x9292a92929294a52) 64) 0xaa9200002a495240) 64) 0x4a49400004924) 64) 0x9554924aaa492000) 64) 0x29494a4a5252929) 64) 0x480000aaa4924924) 64) 0xa4a4a4a4a4a52554) 64) 0xa4aa948000092495) 64) 0x5524924a49248000) 64) 0xa4aa49249292524) 64) 0xa4949280000aaa49) 64) 0x2000024920000292) 64) 0x9292928000080000) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4) 64) 0x200001020000) 64) 0x2040810000081040) 64) 0x8210000102040000) 64) 0x2080001041000010) 64) 0x8208204208208108) 64) 0x4210440000408100) 64) 0x8200002040800) 64) 0x41041082200001) 64) 0x81000010000) 64) 0x1040810408210422) 64) 0x841044108208844) 64) 0x2120842122490000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffff00ffffe) 64) 0x1f80000003f0003) 64) 0xe0000000001ffffe) 64) 0x7ffff00) 64) 0xfc000003f000) 64) 0x7c0000000007ff) 64) 0xff80000000003fff) 64) 0xfc000003e0000007) 64) 0xffff80000007ffff) 64) 0x3f0003e001e00) 64) 0x7c00000f80000) 64) 0xf00000f000300004) 64) 0x4401004010030019) 64) 0x8a5520c006003018) 64) 0x828303030842102) 64) 0x662aa801800cc5) 64) 0x5502084c55508018) 64) 0x1000c0080066529) 64) 0x401800c006003001) 64) 0x994aa008006000c0) 64) 0x4848484848060400) 64) 0xc08019954a001801) 64) 0x2400c048019954a) 64) 0x488180c0280500a) 64) 0x140299554008006) 64) 0x6555000665550121) 64) 0x2121219555195550) 64) 0x0) 64) 0x400d7e006017c00) 64) 0xc03f00004037e001) 64) 0x7c000106040a15e0) 64) 0xc000106082857060) 64) 0x4105f8010417e00) 64) 0x842f800021810244) 64) 0xbc3000010c081225) 64) 0xe18008217c000046) 64) 0x429e30000046429c) 64) 0x60017e0017c00bc0) 64) 0x1082f802105f0088) 64) 0x5e01085e04960018) 64) 0x8880200802006003) 64) 0x41800c00603) 64) 0x10d060606108420) 64) 0x400c000000300180) 64) 0x430800003003) 64) 0x2001801000c000) 64) 0x3001800c00600) 64) 0x30000001000c0018) 64) 0x5b5b5b5b5b00c080) 64) 0x1810030000000300) 64) 0x22d80185b0030000) 64) 0x5b1030180d01a03) 64) 0x40680d0000001000) 64) 0xc0000000c000016d) 64) 0x6d6d6d7ffff7ffff) 64) 0x5555555555555555
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f) 64) 0xfffe000000000000) 64) 0x7ffff8001f8) 64) 0x7ffff00fc00000) 64) 0x3ffff01f0000003) 64) 0xe03e000f80f8003c) 64) 0xf001ffffc03f000) 64) 0xffffe01f8000) 64) 0x7c07800000000) 64) 0x0) 64) 0xf) 64) 0x81f001f03e003c1e) 64) 0xf81e00e1800010) 64) 0x441104411808c2) 64) 0x54a00202301180c0) 64) 0x6040000000008028) 64) 0x230955008c04612a) 64) 0xa0181312aa0130c0) 64) 0x441860220c309a50) 64) 0x840420210108084) 64) 0x26940220c3018602) 64) 0x1212121212100042) 64) 0x8426a8030c044) 64) 0x1098602130c26a80) 64) 0x2100000010120240) 64) 0x4809026a81220c30) 64) 0x9aa00c309aa00848) 64) 0x48484a6a8026a820) 64) 0x2) 64) 0xfc04402022000404) 64) 0x408102bac110203f) 64) 0x408572201f80024) 64) 0x4042b2203e001220) 64) 0x7c07c081f01f0207) 64) 0x81e08112e8807e00) 64) 0x51008974403f000) 64) 0x2880f80f040000a2) 64) 0x3102000a20006) 64) 0x2082020820421045) 64) 0xf03e083e07c10783) 64) 0xc21f03c21c32008a) 64) 0x8822088230118) 64) 0x4046023018) 64) 0xc0c00000000b02d) 64) 0x460000011808c00) 64) 0x3036000003618) 64) 0x8830c0441860000) 64) 0x108084042021010) 64) 0x80000044186030c0) 64) 0x4343434343420008) 64) 0x4001080000061808) 64) 0x821b0c0436180000) 64) 0x43000000616c2d8) 64) 0x5b0b617ffff44186) 64) 0x1860000010d) 64) 0xd0d0d000007ffff) 64) 0x6666666666666666
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7ffff7e0000000) 64) 0x3ffff7c00000003) 64) 0xef80000fbe00003d) 64) 0xe0001ffffdf80000) 64) 0xffffefc00000) 64) 0x7df0000fffff0) 64) 0x7ffff00000) 64) 0x1f8001f8007c00f) 64) 0xbc0001f780003dc0) 64) 0xfbc000ec000000) 64) 0x50140501400a00) 64) 0x14aa000280140000) 64) 0x2100808080100400) 64) 0x28005550a005000a) 64) 0xaa084100aaa83600) 64) 0x501b00280d800a52) 64) 0x8b005802c01600b0) 64) 0x2954280d801b002) 64) 0x8282828282c01058) 64) 0x20b002a94360050) 64) 0x141b002836002a94) 64) 0x2820c060340680d0) 64) 0x1a03402aa8280d80) 64) 0xaaa0d800aaa0a0a) 64) 0xa0a082aaa02aa80) 64) 0x0) 64) 0x880804404040880) 64) 0x81020400a0204082) 64) 0x828d704fc002040) 64) 0x8046b04f80082040) 64) 0x7df00101f7c00407) 64) 0xbc010132e13f0008) 64) 0x820099709f80040) 64) 0x4100fbe0080953c4) 64) 0x8042004a9c40808) 64) 0x403f0403f080f881) 64) 0xf780103ef00207b8) 64) 0x41f78041d841010) 64) 0xa0280a0280140) 64) 0x50028000) 64) 0xd60101010160580) 64) 0x50000001400a000) 64) 0x3586bffff86c0) 64) 0xa03600501b00000) 64) 0x1600b005802c016) 64) 0x501b003600) 64) 0x585858585858020b) 64) 0x4160000006c00a) 64) 0x2c3600586c00000) 64) 0x584180c06c0d81b) 64) 0x3606c00000501b0) 64) 0x1b000000161) 64) 0x6161617ffff00000) 64) 0x8787878787878787
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffe) 64) 0xfc0007ffffbf7c00) 64) 0x0) 64) 0x3ffff7df7ffff78) 64) 0xfbefbf780) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x7ffff7ffff) 64) 0x7c00001fbef00000) 64) 0x1f7befb8000) 64) 0xfbdef600000000) 64) 0x50001550015b6000) 64) 0xc603280000000049) 64) 0xa00b600b5800a) 64) 0x80031818adb00063) 64) 0x31ad80630300000) 64) 0x5540002aa0003300) 64) 0xc0005ad80016b600) 64) 0xcc062aa00009248) 64) 0x2d802d800001500) 64) 0x2a000cc06000000) 64) 0x924801248cc07) 64) 0x2a00248006d600) 64) 0x1b5800cc0c2aa000) 64) 0x330304923303400b) 64) 0x600b60cc0c0cc0c0) 64) 0x0) 64) 0x1009008048097c09) 64) 0x1f8000bac247ef80) 64) 0x24808100089) 64) 0x142b48fbe85748f) 64) 0x1f7df7ef0) 64) 0x52020400) 64) 0x1240400290102000) 64) 0x9202104210400508) 64) 0x2840442bc842bc) 64) 0x8f800003f7de0000) 64) 0x210420bef7df7000) 64) 0x1f7bdec0000120) 64) 0xa0002aa002b6c00) 64) 0x5000000001b) 64) 0x60014016c016b001) 64) 0x5000000015b60000) 64) 0x35b0000000000) 64) 0xaa8000554000000) 64) 0xb5b0002d6c0) 64) 0x55400036db) 64) 0x5b005b000002a0) 64) 0x5400000000000a) 64) 0xa8036db006db7fff) 64) 0xf005400db000dac0) 64) 0x36b000000055400) 64) 0x1b6dffffc01) 64) 0x6c016c0000000000) 64) 0xad52ad52ad52ad52
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffff7df7ffff7b) 64) 0xefbefde000000000) 64) 0x0) 64) 0xffffefdfbfff) 64) 0xfdf0000000000000) 64) 0x7ffff7ffff) 64) 0x7dfbf7c000000000) 64) 0x1f7befbbdde) 64) 0xf600000000000000) 64) 0x155554000000) 64) 0x633000000149200) 64) 0x9292000000) 64) 0x1998a4952403) 64) 0x3380000033300000) 64) 0x555b6d8000000318) 64) 0xc0005adad6c00000) 64) 0xc662aa49240000) 64) 0x2dad8000000155a) 64) 0xd800000cc6124900) 64) 0x1b6dad80000cc6) 64) 0x2a49000006d6da) 64) 0xc000000ccc2aa492) 64) 0x33340000333000b) 64) 0x6b60000ccc00ccc0) 64) 0x0) 64) 0x2102010810101102) 64) 0x204080300808104) 64) 0x1041041010204102) 64) 0x24ab10fbe95710f) 64) 0x7df7dfbc00000000) 64) 0x4084040810) 64) 0x20808a9721fbf2a5) 64) 0xe43e000000020210) 64) 0x1010808529d0529d) 64) 0xfbf7ef800000000) 64) 0x4208413ef7df77bb) 64) 0xdec0000000002040) 64) 0x2aaaa800000) 64) 0x2b6c0) 64) 0x16d6c00000) 64) 0x15b6adbf) 64) 0xfff8000000000000) 64) 0xaab6db000000000) 64) 0xb5b5ad80000) 64) 0x555b6d8000) 64) 0x5b5b00000002ab) 64) 0x5b0000000006db60) 64) 0x36db5b0000000) 64) 0x55b600000dadb) 64) 0x58000000000555b6) 64) 0xdffffc0000000001) 64) 0x6d6c000000000000) 64) 0xc99b3664c99b3664
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7ffff7efdffffe) 64) 0xf800000000000000) 64) 0x0) 64) 0x1ffffdfbf7ff) 64) 0xffbe000000000000) 64) 0xfffff7) 64) 0xffffbf0000000000) 64) 0xf) 64) 0xbdf7dc0000000000) 64) 0x0) 64) 0x55400000000000) 64) 0x18cc000292400000) 64) 0x920000000000) 64) 0x292066640000000c) 64) 0xcc000000ccc036db) 64) 0xc63) 64) 0xb5b000000000000) 64) 0x319800092492492) 64) 0xd800000002d6c000) 64) 0x3318249255) 64) 0x56c0000000003318) 64) 0x924936b00000) 64) 0x3330000924) 64) 0xccc89240ccc8b60) 64) 0x3330033300) 64) 0x0) 64) 0x4203021018202203) 64) 0x408100c00c10208) 64) 0x208a5718fdfa95e3) 64) 0x1f10218104204181) 64) 0x820820420820810) 64) 0x192e63f7e64) 64) 0xbcc7c40430204101) 64) 0x6040000000c53d8) 64) 0x629ec7e201182011) 64) 0x8104081041040001) 64) 0xf7befb8420841110) 64) 0x8842108840004060) 64) 0xaa80000000000) 64) 0x56d80000) 64) 0x156c000000001) 64) 0x556dffffc0000000) 64) 0x6db) 64) 0x6000000000000000) 64) 0x16b600000000000) 64) 0x555b6db6db) 64) 0x5b000000005ad800) 64) 0x6db6a) 64) 0xaad8000000000000) 64) 0x55b6db6d60000) 64) 0x555b6) 64) 0xdffffdb6dffffd6c) 64) 0x0) 64) 0xa4b692d25b496d2d
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffe) 64) 0xfdfbf00000000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xfffff7) 64) 0xffffbf7ffff7ffff) 64) 0x7dfbf7dfbef7dee0) 64) 0x0) 64) 0x0) 64) 0x5500000000000000) 64) 0x800f284800000000) 64) 0xab6b6b6b52d40) 64) 0x2007800000040) 64) 0xf00000400f00000) 64) 0x2003) 64) 0xc109084842421210) 64) 0x8801f00000000000) 64) 0x425508) 64) 0x4aa108801f000000) 64) 0x801e) 64) 0x2adb6da6a4d49a) 64) 0x935268803e000000) 64) 0x200f0000200f0000) 64) 0x803c0803c0) 64) 0x0) 64) 0x80340401a0417c34) 64) 0x1fbf7e100d000010) 64) 0x18a020400614) 64) 0x400ca0208018a02) 64) 0x1041040841041021) 64) 0x842080708081001) 64) 0xc10100384040800e) 64) 0x808208420887be0) 64) 0x43df07e43de043de) 64) 0xfbf7efbf7defbdc) 64) 0x8010000801000201) 64) 0x4010008200680) 64) 0xaa0000000000000) 64) 0x55b00000000) 64) 0x156d6d6d6b5ac) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x16b6b5b5adad6d6) 64) 0xb7ffff0000000000) 64) 0x5adaab) 64) 0x5b556b7ffff00000) 64) 0x0) 64) 0x55b6db6d6dadb) 64) 0x5b6b6d7ffff00000) 64) 0x0) 64) 0x0) 64) 0x9c718e31c738e31c
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f) 64) 0xfffefffff7e00000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x1ffffdfbf7ff) 64) 0xffbeffffefdfbfff) 64) 0xfdf7df7bee000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x15) 64) 0x3) 64) 0xf00292b6d5b692) 64) 0x6b60000000000000) 64) 0xc078000000180) 64) 0xf00000180f001249) 64) 0x924800492c07c) 64) 0x0) 64) 0x301e000000000000) 64) 0x2948052) 64) 0x900a5303e036db55) 64) 0x56d2492da49303e0) 64) 0x2d80000000000000) 64) 0x303c0000000) 64) 0xc0f00000c0f00000) 64) 0x303c0303c00) 64) 0x2) 64) 0xfc5817e2c0fc4058) 64) 0x810202016020400) 64) 0x60c040801818) 64) 0x8030c0410060c04) 64) 0x2082081082082042) 64) 0x1084111bf03f7e46) 64) 0xfe07c8df81fbf237) 64) 0xf03efbef7dc09c00) 64) 0x4e001004e0004e0) 64) 0x208102082082108) 64) 0x1042082000) 64) 0x8221080000b02) 64) 0xa000000000000000) 64) 0x55b56dab6db) 64) 0x6d6c000000000000) 64) 0x0) 64) 0x6db) 64) 0x6aab6db555b6dfff) 64) 0xfc00000000000000) 64) 0x0) 64) 0x5adaab) 64) 0x5b556b7ffff6db6a) 64) 0xaadb6db5b6db7fff) 64) 0xf5b0000000000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xd6a52b5a95ad4a56
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7ffff7efdffffe) 64) 0xfbffff7df7ffff7b) 64) 0xefbefdefbefbf7bd) 64) 0xef7dc00000000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x55555555492a48) 64) 0x1f00000000000000) 64) 0x0) 64) 0x78000000000f) 64) 0xf0002492) 64) 0x5552492aa9240f80) 64) 0xa5252929494a4a5) 64) 0x3e002aadb6db6da) 64) 0xdadadadad8000000) 64) 0x3c00000000) 64) 0x3c00) 64) 0x0) 64) 0x3c00000000) 64) 0xf0000000f000000) 64) 0x3c0003c000) 64) 0x3) 64) 0x60180300818060) 64) 0x102040c018040820) 64) 0x410c7f00fdfb1fe0) 64) 0x1f63f00fbec7f00f) 64) 0x7df7dfbdf7df7ef7) 64) 0xbdefba1c00102087) 64) 0x210e000810438) 64) 0x1041084110e000) 64) 0x8700020870008700) 64) 0x410204104104210) 64) 0x0) 64) 0x8c02) 64) 0xaaaaaaaaaaab6d5b) 64) 0x7ffff00000000000) 64) 0x0) 64) 0x0) 64) 0x6db) 64) 0x6aab6db555b6dfff) 64) 0xfd6b6b5b5adad6d6) 64) 0xb7ffff555b6db6db) 64) 0x5b5b5b5b5b000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xe739cc6319ce7398
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f) 64) 0xfffefffff7effffe) 64) 0xfdfbf7ffffbf7dfb) 64) 0xef00000000000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x15) 64) 0x5500000000124093) 64) 0xe0002ad8248124db) 64) 0x4a6a242424a5a96a) 64) 0x824f8000092049f0) 64) 0x129a5f00018000) 64) 0xf000) 64) 0x0) 64) 0x3c00000000000000) 64) 0x0) 64) 0x3c000000000) 64) 0x3c000) 64) 0x0) 64) 0x3c000000000) 64) 0xf0000000f0000000) 64) 0x3c0003c0000) 64) 0x3) 64) 0xff801ffc00fdff80) 64) 0x1fbf7effe007efbf) 64) 0x7def80008103e000) 64) 0x107c000820f80008) 64) 0x4104102104104084) 64) 0x210823e0002040f8) 64) 0x41f00010207c0) 64) 0x208200001f0000) 64) 0xf800040f8000f800) 64) 0x820408200008001) 64) 0x420822084104422) 64) 0x109040001100f002) 64) 0xaaaaaaaaaaab6d5b) 64) 0x7ffff55b56dab6db) 64) 0x6d6d56d6d6d6b5ad) 64) 0x556dffffd5b6adbf) 64) 0xfffb5b6bffffb000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0xad6b5ad6b4a5294a
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3) 64) 0xffffdffffefdffff) 64) 0xdfbf7efffff7efbf) 64) 0x7deffffefdfbffff) 64) 0xdf7fffefbeffffef) 64) 0x7df7dfbdf7df7ef7) 64) 0xbdefbbffffbf7eff) 64) 0xfff7dffffdfbf7ff) 64) 0xffbefbef7ddffffe) 64) 0xfffff7effffeffff) 64) 0xefbf7efbf7defbdd) 64) 0xf7befbbef7df77bb) 64) 0xdedf7bdeddb6fffa) 64) 0xaaaaaaaaaaab6d5b) 64) 0x7ffff55b56dab6db) 64) 0x6d6d56d6d6d6b5ad) 64) 0x556dffffd5b6adbf) 64) 0xfffb5b6bffffb6db) 64) 0x6aab6db555b6dfff) 64) 0xfd6b6b5b5adad6d6) 64) 0xb7ffff555b6db6db) 64) 0x5b5b5b5b5b5adaab) 64) 0x5b556b7ffff6db6a) 64) 0xaadb6db5b6db7fff) 64) 0xf5b55b6db6d6dadb) 64) 0x5b6b6d7ffff555b6) 64) 0xdffffdb6dffffd6d) 64) 0x6d6d6d7ffff7ffff) 64) 0xfffffff7dfed6f7f
def bigNat_14 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10842108) 64) 0x4210842108421084) 64) 0x2108420000000000) 64) 0x0) 64) 0x0) 64) 0x108) 64) 0x4210842100000000) 64) 0x0) 64) 0x100000
def bigNat_15 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10000000) 64) 0x10800000000000) 64) 0x1084210800) 64) 0x21) 64) 0x842108421084200) 64) 0x8) 64) 0x8000084) 64) 0x2108420000000000) 64) 0x8000
def bigNat_16 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4000000100001004) 64) 0x20000010000) 64) 0x4000002000400) 64) 0x40000020000200) 64) 0x20000200002000) 64) 0x2000000000) 64) 0x400000010000) 64) 0x80000002000000
def bigNat_17 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x200000000000080) 64) 0x2008420000000800) 64) 0x200000108400) 64) 0x2000001084200) 64) 0x1084210842000) 64) 0x100001000) 64) 0x20000000800) 64) 0x4000000000001
def bigNat_18 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x800000) 64) 0x42100000000) 64) 0x1000000042) 64) 0x1084200000000021) 64) 0x842000000000010) 64) 0x8421084200000000) 64) 0x4000000000400080) 64) 0x1084210800) 64) 0x400
def bigNat_19 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x100) 64) 0x10000000400000) 64) 0x108000000200000) 64) 0x1000000800000001) 64) 0x8000080000) 64) 0x8000080000800000) 64) 0x800000000000) 64) 0x100000004000002) 64) 0x800000000
def bigNat_20 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10842108) 64) 0x4200000000000000) 64) 0x1084210842) 64) 0x1084210842108400) 64) 0x0) 64) 0x100) 64) 0x8421000) 64) 0x0) 64) 0x200000000000
def bigNat_21 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x40000) 64) 0x8421080) 64) 0x80000040) 64) 0x10842100000) 64) 0x108420000010) 64) 0x8420000010842000) 64) 0x200000000020004) 64) 0x1000000042) 64) 0x1084000000000020
def bigNat_22 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x8) 64) 0x802000020000) 64) 0x100400000000000) 64) 0x80000040008000) 64) 0x800000400004000) 64) 0x400004000040000) 64) 0x40000000000) 64) 0x8000000200000) 64) 0x1000000040000000
def bigNat_23 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2000) 64) 0x40008000004) 64) 0x2000000004000002) 64) 0x10000000020) 64) 0x100001000010) 64) 0x1000010000000) 64) 0x10000000000000) 64) 0x2000000080000040) 64) 0x10000000000
def bigNat_24 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1f) 64) 0xfffefffff7effffe) 64) 0xfdfbf7ffffbf7dfb) 64) 0xef7ffff7efdffffe) 64) 0xfbffff7df7ffff7b) 64) 0xefbefdefbefbf7bd) 64) 0xef7ddffffdfbf7ff) 64) 0xffbeffffefdfbfff) 64) 0xfdf7df7beefffff7) 64) 0xffffbf7ffff7ffff) 64) 0x7dfbf7dfbef7deef) 64) 0xbdf7ddf7befbbdde) 64) 0xf6fbdef6edb7ffd5) 64) 0x55555555555b6adb) 64) 0xffffaadab6d5b6db) 64) 0x6b6ab6b6b6b5ad6a) 64) 0xab6ffffeadb56dff) 64) 0xffdadb5ffffdb6db) 64) 0x555b6daaadb6ffff) 64) 0xeb5b5adad6d6b6b5) 64) 0xbffffaaadb6db6da) 64) 0xdadadadadad6d55a) 64) 0xdaab5bffffb6db55) 64) 0x56db6dadb6dbffff) 64) 0xadaadb6db6b6d6da) 64) 0xdb5b6bffffaaadb6) 64) 0xffffedb6ffffeb6b) 64) 0x6b6b6bffffbffff8) 64) 0x3) 64) 0xffffdffffefdffff) 64) 0xdfbf7efffff7efbf) 64) 0x7deffffefdfbffff) 64) 0xdf7fffefbeffffef) 64) 0x7df7dfbdf7df7ef7) 64) 0xbdefbbffffbf7eff) 64) 0xfff7dffffdfbf7ff) 64) 0xffbefbef7ddffffe) 64) 0xfffff7effffeffff) 64) 0xefbf7efbf7defbdd) 64) 0xf7befbbef7df77bb) 64) 0xdedf7bdeddb6fffa) 64) 0xaaaaaaaaaaab6d5b) 64) 0x7ffff55b56dab6db) 64) 0x6d6d56d6d6d6b5ad) 64) 0x556dffffd5b6adbf) 64) 0xfffb5b6bffffb6db) 64) 0x6aab6db555b6dfff) 64) 0xfd6b6b5b5adad6d6) 64) 0xb7ffff555b6db6db) 64) 0x5b5b5b5b5b5adaab) 64) 0x5b556b7ffff6db6a) 64) 0xaadb6db5b6db7fff) 64) 0xf5b55b6db6d6dadb) 64) 0x5b6b6d7ffff555b6) 64) 0xdffffdb6dffffd6d) 64) 0x6d6d6d7ffff7ffff) 64) 0xffffffffffffffff
def bigNat_25 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x108421084) 64) 0x2108421084210842) 64) 0x1084210842108421) 64) 0x842108421084210) 64) 0x8421084210842108) 64) 0x4210842108421084) 64) 0x2108421084210842) 64) 0x1084210842108421) 64) 0x842108421084210
def bigNat_26 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x19ce719c6) 64) 0x739ce739be319d5f) 64) 0x17cdf17ce2d8c671) 64) 0x8bdb18c6739b5f17) 64) 0xc5f38be738bdef8c) 64) 0x6718c5ed7bdef6c6) 64) 0x2f5b56d7ad6d5b5e) 64) 0xb4ad6d7ad6b4b529) 64) 0x5ada518c6349ce72
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  deriving DecidableEq
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 1795
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63, 83), (83, 103), (103, 105), (105, 108), (108, 111), (111, 113), (113, 116), (116, 119), (119, 121), (121, 124), (124, 127), (127, 129), (129, 132), (132, 135), (135, 137), (137, 157), (157, 160), (160, 163), (163, 166), (166, 169), (169, 189), (189, 192), (192, 195), (195, 198), (198, 201), (201, 203), (203, 205), (205, 207), (207, 209), (209, 211), (211, 231), (231, 233), (233, 236), (236, 239), (239, 242), (242, 244), (244, 247), (247, 250), (250, 253), (253, 255), (255, 258), (258, 261), (261, 264), (264, 266), (266, 269), (269, 272), (272, 275), (275, 277), (277, 280), (280, 283), (283, 286), (286, 289), (289, 292), (292, 295), (295, 298), (298, 301), (301, 303), (303, 305), (305, 307), (307, 310), (310, 313), (313, 315), (315, 335), (335, 338), (338, 341), (341, 344), (344, 347), (347, 350), (350, 353), (353, 355), (355, 358), (358, 361), (361, 364), (364, 367), (367, 370), (370, 373), (373, 376), (376, 378), (378, 380), (380, 382), (382, 384), (384, 386), (386, 388), (388, 391), (391, 394), (394, 397), (397, 400), (400, 403), (403, 423), (423, 426), (426, 428), (428, 431), (431, 433), (433, 435), (435, 437), (437, 439), (439, 442), (442, 445), (445, 447), (447, 450), (450, 452), (452, 454), (454, 456), (456, 458), (458, 461), (461, 464), (464, 466), (466, 469), (469, 471), (471, 474), (474, 477), (477, 479), (479, 482), (482, 485), (485, 487), (487, 490), (490, 493), (493, 495), (495, 498), (498, 501), (501, 503), (503, 506), (506, 509), (509, 511), (511, 514), (514, 517), (517, 520), (520, 523), (523, 526), (526, 529), (529, 532), (532, 535), (535, 538), (538, 541), (541, 543), (543, 545), (545, 547), (547, 549), (549, 551), (551, 571), (571, 574), (574, 576), (576, 579), (579, 581), (581, 584), (584, 587), (587, 589), (589, 592), (592, 594), (594, 597), (597, 600), (600, 602), (602, 605), (605, 607), (607, 610), (610, 613), (613, 615), (615, 618), (618, 620), (620, 623), (623, 626), (626, 628), (628, 631), (631, 633), (633, 653), (653, 656), (656, 659), (659, 662), (662, 665), (665, 667), (667, 669), (669, 671), (671, 673), (673, 675), (675, 678), (678, 681), (681, 684), (684, 687), (687, 690), (690, 692), (692, 694), (694, 696), (696, 698), (698, 700), (700, 703), (703, 706), (706, 709), (709, 712), (712, 715), (715, 718), (718, 738), (738, 740), (740, 743), (743, 746), (746, 749), (749, 751), (751, 754), (754, 774), (774, 777), (777, 780), (780, 782), (782, 784), (784, 787), (787, 790), (790, 793), (793, 795), (795, 797), (797, 817), (817, 820), (820, 823), (823, 825), (825, 827), (827, 829), (829, 831), (831, 833), (833, 836), (836, 838), (838, 841), (841, 843), (843, 846), (846, 848), (848, 851), (851, 853), (853, 856), (856, 859), (859, 861), (861, 864), (864, 867), (867, 869), (869, 872), (872, 875), (875, 877), (877, 879), (879, 881), (881, 884), (884, 887), (887, 889), (889, 892), (892, 895), (895, 898), (898, 901), (901, 904), (904, 907), (907, 910), (910, 912), (912, 914), (914, 917), (917, 920), (920, 923), (923, 925), (925, 927), (927, 930), (930, 933), (933, 935), (935, 937), (937, 939), (939, 959), (959, 962), (962, 965), (965, 967), (967, 969), (969, 972), (972, 975), (975, 978), (978, 980), (980, 982), (982, 984), (984, 986), (986, 988), (988, 990), (990, 992), (992, 994), (994, 996), (996, 998), (998, 1000), (1000, 1002), (1002, 1004), (1004, 1006), (1006, 1008), (1008, 1010), (1010, 1012), (1012, 1014), (1014, 1016), (1016, 1018), (1018, 1020), (1020, 1022), (1022, 1024), (1024, 1026)]
def segsY : List (ℕ × ℕ) := [(1026, 1040), (1040, 1043), (1043, 1046), (1046, 1049), (1049, 1053), (1053, 1056), (1056, 1061), (1061, 1066), (1066, 1071), (1071, 1077), (1077, 1080), (1080, 1085), (1085, 1090), (1090, 1094), (1094, 1099), (1099, 1103), (1103, 1109), (1109, 1115), (1115, 1120), (1120, 1126), (1126, 1130), (1130, 1136), (1136, 1142), (1142, 1147), (1147, 1153), (1153, 1157), (1157, 1162), (1162, 1168), (1168, 1173), (1173, 1179), (1179, 1186), (1186, 1192), (1192, 1199), (1199, 1206), (1206, 1212), (1212, 1232), (1232, 1252), (1252, 1259), (1259, 1280), (1280, 1301), (1301, 1305), (1305, 1311), (1311, 1316), (1316, 1322), (1322, 1328), (1328, 1334), (1334, 1355), (1355, 1362), (1362, 1369), (1369, 1389), (1389, 1395), (1395, 1416), (1416, 1423), (1423, 1430), (1430, 1450), (1450, 1454), (1454, 1460), (1460, 1465), (1465, 1470), (1470, 1475), (1475, 1480), (1480, 1487), (1487, 1493), (1493, 1499), (1499, 1505), (1505, 1510), (1510, 1517), (1517, 1523), (1523, 1529), (1529, 1535), (1535, 1540), (1540, 1560), (1560, 1566), (1566, 1572), (1572, 1591), (1591, 1597), (1597, 1618), (1618, 1625), (1625, 1632), (1632, 1652), (1652, 1657), (1657, 1663), (1663, 1670), (1670, 1676), (1676, 1683), (1683, 1704), (1704, 1711), (1711, 1718), (1718, 1725), (1725, 1745), (1745, 1752), (1752, 1773), (1773, 1794)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_family {I : Type*} {f : I → ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : ∀ i, modeF n e (mid (f i) m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, (∀ i, f i z' r = false) ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      (∀ i, child (f i) g mk z' = false) → ∃ z' r, (∀ i, f i z' r = false) ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, fun i => child_sound X h1 h2 hmin hk (h4 i), h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    exact fin hput c3 c4 (fun i => (kids_false (mid_false (modeF_false (hp i) (fun h => by omega) (fun h => by omega)) hguard)).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 (fun i => (kids_false (mid_false (modeF_false (hp i) (fun h => by omega) (fun h => Or.inr (fc q2))) hguard)).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 (fun i => (kids_false (mid_false (modeF_false (hp i) (fun h => by omega) (fun h => Or.inl (fa q1))) hguard)).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 (fun i => (kids_false (mid_false (modeF_false (hp i) (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard)).1 (b0 (fa q1)) (b0 (fc q2)))
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  obtain ⟨z', r, hf, h2, h3⟩ := gate_family (I := Unit) X hs hm hk hd hn hSe hb hl ha hc (fun _ => pair_false hp d')
  exact ⟨z', r, hf (), h2, h3⟩
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : PEqualNP.Outside.L_meta_136366.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (PEqualNP.Outside.L_meta_136366.X → PEqualNP.Outside.L_meta_136366.X → Bool) → List PEqualNP.Outside.L_meta_136366.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg PEqualNP.Outside.L_meta_136366.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (PEqualNP.Outside.L_meta_136366.X → PEqualNP.Outside.L_meta_136366.X → Bool) → List PEqualNP.Outside.L_meta_136366.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.L_meta_136366.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_13
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 239
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : PEqualNP.Outside.L_meta_136366.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg PEqualNP.Outside.L_meta_136366.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : ∀ e ∈ Q, L ≤ e.2 + 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j hj => by have := hL _ (hPget j hj).2; omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Q.all (fun x => Nat.ble e.2 (x.2 + 16)) && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (fun x hx => Nat.le_of_ble_eq_true (h.1.2 x hx)) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
structure Sh where
  h1 : ℕ
  op : ℕ
  h2 : ℕ
  hn2 : ℕ
  hn1 : ℕ
  hp1 : ℕ
  p2n : ℕ
def opOk (opM : ℕ) (d' : Bool) : Bool := Nat.beq opM (bif d' then 1 else 0) || Nat.ble 2 opM
noncomputable def pairO (opM : ℕ) (h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a c : X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (pair h a c)
      (X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
        h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) c) a)
      (Nat.beq opM 1))
    (X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' =>
      h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)) c) a)
    (Nat.beq opM 0)
noncomputable def nodeO (opM : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pairO opM (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pairO opM (f1 h)) xs) (go (pairO opM (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
noncomputable def pairsNC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (scan (fun a => scan (fun c => Bool.rec (motive := fun _ => Bool) false (h a c) (hb H (Nat.add a.s c.s))) (fs xs)) (fr xs))
    true (pairsC H h (fr xs))
def fw (H : ℕ) (v : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun w _ ih => Bool.rec (motive := fun _ => List W) ih (w :: ih) (hb H w.s)) v
noncomputable def pairsPC (Hp q : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => Bool.rec (motive := fun _ => Bool) false
    (scan (fun c => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (h a c) (hb Hp c.s))
      false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
noncomputable def mvC (H2 Hn Hp p2n : ℕ) (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
              node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
              m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v))
            (Nat.beq p2n 1))
          true
          (Bool.rec (motive := fun _ => Bool) false
            (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsPC Hp q))
            (!Nat.beq Hp 0)))))
        m g (Nat.sub (Nat.sub k s) y) n z 0 v (fw Hn v)))
      (!Nat.beq Hn 0))
    true
    (Bool.rec (motive := fun _ => Bool) false
      (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v (pairsNC H2))
      (!Nat.beq H2 0))) v.length
noncomputable def topS (l m g K H2 Hn2 k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (mvC H2 Hn2 FF 1 (look l m g K) l m g k t z v y)
        true
        (Bool.rec (motive := fun _ => Bool) false
          (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H2 h (fs xs)))
          (!Nat.beq H2 0))))
    true (Nat.ble v.length 1)
noncomputable def topC2 (l m g K : ℕ) (p : Sh) (k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (mvC (bif Nat.beq p.p2n 1 then FF else 0) p.hn1 p.hp1 p.p2n (look l m g K) l m g k t z v y)
        true
        (Bool.rec (motive := fun _ => Bool) false
          (nodeO p.op (topS l m g K p.h2 p.hn2 (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC p.h1 h (fs xs)))
          (!Nat.beq p.h1 0))))
    true (Nat.ble v.length 1)
noncomputable def startv2 (l m g B K t p : ℕ) (sh : Sh) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC2 l m g K sh K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
def frcSh (sh : Sh) (f : Sh → Bool) : Bool :=
  st sh.h1 fun h1 => st sh.h2 fun h2 => st sh.hn2 fun hn2 => st sh.hn1 fun hn1 => st sh.hp1 fun hp1 =>
    f ⟨h1, sh.op, h2, hn2, hn1, hp1, sh.p2n⟩
lemma frcSh_eq (sh : Sh) (f : Sh → Bool) : frcSh sh f = f sh := by
  cases sh; simp only [frcSh, st_eq]
noncomputable def chk2 (E Q : List (ℕ × ℕ)) (Z K t : ℕ) (sh : Sh) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      frcSh sh fun sh => anySub (pos t) l v 0 (fun r => startv2 l m g B K t p sh r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
def mFull2 (M : List Sh) : Bool :=
  (List.range MM).all (fun r1 =>
    [false, true].all (fun d' =>
      M.any (fun p => hb p.h1 r1 && opOk p.op d' && Nat.beq p.h2 FF && Nat.beq p.hn2 FF) ||
      (let Ms := M.filter (fun p => hb p.h1 r1 && opOk p.op d')
       (List.range MM).all (fun r2 => Ms.any (fun p => hb p.h2 r2)) &&
       (List.range MM).all (fun r2 => Ms.any (fun p => hb p.hn2 r2))))) &&
  (List.range MM).all (fun rn =>
    M.any (fun p => hb p.hn1 rn && Nat.beq p.hp1 FF && Nat.beq p.p2n 1) ||
    (let Ms := M.filter (fun p => hb p.hn1 rn)
     (List.range MM).all (fun rp => Ms.any (fun p => hb p.hp1 rp)) &&
     Ms.any (fun p => Nat.beq p.p2n 1)))
lemma hb_FF_all : (List.range MM).all (fun r => hb FF r) = true := by decide +kernel
lemma hb_FF (x : ℕ) : hb FF x = true := by
  rw [hb_mod]; exact List.all_eq_true.1 hb_FF_all (x % MM) (List.mem_range.2 (Nat.mod_lt x (by decide)))
lemma hb_ne_zero {H x : ℕ} (h : hb H x = true) : Nat.beq H 0 = false := by
  cases h0 : Nat.beq H 0 with
  | false => rfl
  | true =>
    have he := Nat.eq_of_beq_eq_true h0; subst he
    simp [hb] at h
lemma pairO_false {opM : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W} {d' : Bool}
    (hp : pairO opM h (mkx d l o a) (mkx d l o c) = false) (ho : opOk opM d' = true) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  unfold pairO at hp; rw [bR, bR] at hp
  unfold opOk at ho
  cases h0 : Nat.beq opM 0 with
  | true =>
    have he0 := Nat.eq_of_beq_eq_true h0; subst he0
    cases d'
    · simpa [mkx, dfc, opW, h0] using hp
    · simp at ho
  | false =>
    rw [h0, Bool.cond_false] at hp
    cases h1 : Nat.beq opM 1 with
    | true =>
      have he1 := Nat.eq_of_beq_eq_true h1; subst he1
      cases d'
      · simp at ho
      · simpa [mkx, dfc, opW, h1] using hp
    | false =>
      rw [h1, Bool.cond_false] at hp
      exact pair_false hp d'
lemma nodeO_eq (opM : ℕ) (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    nodeO opM f d l m g e n z v go = go (pairO opM (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold nodeO modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma pairwise_dir {α : Type*} {xs : List α} {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    (∀ R : α → α → Prop, xs.Pairwise R → R x y) ∨ (∀ R : α → α → Prop, xs.Pairwise R → R y x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  have hij : i ≠ j := fun e => hne (by subst e; rfl)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact Or.inl fun R hR => List.pairwise_iff_getElem.1 hR i j hi hj h
  · exact Or.inr fun R hR => List.pairwise_iff_getElem.1 hR j i hj hi h
lemma fw_mem {H : ℕ} {v : List W} {w : W} (hw : w ∈ v) (hh : hb H w.s = true) : w ∈ fw H v := by
  induction v with
  | nil => simp at hw
  | cons x xs ih =>
    change w ∈ Bool.rec (motive := fun _ => List W) (fw H xs) (x :: fw H xs) (hb H x.s)
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hh]; simp
    · cases hb H x.s
      · exact ih hw
      · exact List.mem_cons_of_mem _ (ih hw)
lemma pairsPC_false {Hp : ℕ} {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X}
    (hp : pairsPC Hp q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) (hh : hb Hp c.s = true) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rw [beq_f hcq, Bool.cond_false, hh, Bool.cond_true] at h2
  exact h2
lemma pairsNC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsNC H h xs = false) {a c : X}
    (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (hr : a.w.r = 0 ∨ c.w.r = 0) (hh : hb H (a.s + c.s) = true) :
    h a c = false ∨ h c a = false := by
  simp only [pairsNC, bR] at hp
  cases h1 : pairsC H h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, Bool.cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · have hpw := pairsC_false h1
        have : Std.Symm (fun x y : PEqualNP.Outside.L_meta_136366.X => hb H (x.s + y.s) = true → (h x y = false ∨ h y x = false)) :=
          ⟨fun x y f e => (f (by rw [Nat.add_comm]; exact e)).symm⟩
        exact (hpw.imp (S := fun x y => hb H (x.s + y.s) = true → (h x y = false ∨ h y x = false)) fun f e => Or.inl (f e)).forall
          (fr_mem ha hra) (fr_mem hc hrc) hne hh
      · have h2 := scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc)
        beta_reduce at h2
        have h3 : hb H (Nat.add a.s c.s) = true := hh
        rw [h3, Bool.cond_true] at h2; exact Or.inl h2
    · have hrc := hr.resolve_left hra
      have h2 := scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra)
      beta_reduce at h2
      have h3 : hb H (Nat.add c.s a.s) = true := by change hb H (c.s + a.s) = true; rw [Nat.add_comm]; exact hh
      rw [h3, Bool.cond_true] at h2; exact Or.inr h2
lemma mvC_false (H2 Hn Hp p2n : ℕ) (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ)
    (h : mvC H2 Hn Hp p2n F l m g k t z v y = false) :
    (Nat.beq H2 0 = false → node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (pairsNC H2) = false) ∧
    (Nat.beq Hn 0 = false → ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif (bif (!Nat.beq Hp 0) then node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsPC Hp q) else false) then true
      else (bif Nat.beq p2n 1 then
        prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
          node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
          m g (k - 1 - s - y) v.length z (q + 1) v v)
        else false))))
      m g (k - s - y) v.length z 0 v (fw Hn v) = false) := by
  change (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
              node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
              m g (k - 1 - s - y) v.length z (q + 1) v v))
            (Nat.beq p2n 1))
          true
          (Bool.rec (motive := fun _ => Bool) false
            (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsPC Hp q))
            (!Nat.beq Hp 0)))))
        m g (k - s - y) v.length z 0 v (fw Hn v)))
      (!Nat.beq Hn 0))
    true
    (Bool.rec (motive := fun _ => Bool) false
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v (pairsNC H2))
      (!Nat.beq H2 0)) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases hA : (bif (!Nat.beq H2 0) then node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (pairsNC H2) else false) with
  | true => rw [hA] at h; simp at h
  | false =>
    rw [hA, Bool.cond_false] at h
    constructor
    · intro h2; rw [h2] at hA; simpa using hA
    · intro hn s hs; subst hs; rw [hn, Bool.not_false, Bool.cond_true] at h; exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nodeO_bi_family {I : Type*} {f : I → ℕ → List W → Bool} {opM h1 : I → ℕ} {d : Bool} {e n z t k k' : ℕ}
    {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb_bi : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hxr : ∀ w ∈ v, w.s = x → w.r ≠ 0) (hyr : ∀ w ∈ v, w.s = y → w.r ≠ 0)
    (hI : ∀ i : I, hb (h1 i) (x + y) = true ∧ opOk (opM i) d' = true ∧
      nodeO (opM i) (f i) d l m g e n z v (fun h xs => pairsC (h1 i) h (fs xs)) = false) :
    ∃ z' r, (∀ i : I, f i z' r = false) ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb_bi.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb_bi.sub.2.1
  set xs := fs (v.map (mkx d l (wst d l v)))
  have hax : mkx d l (wst d l v) a ∈ xs := fs_mem (List.mem_map_of_mem ha) (hxr a ha rfl)
  have hcx : mkx d l (wst d l v) c ∈ xs := fs_mem (List.mem_map_of_mem hc) (hyr c hc rfl)
  have hne : mkx d l (wst d l v) a ≠ mkx d l (wst d l v) c := fun e => hb_bi.1 (congrArg PEqualNP.Outside.L_meta_136366.X.s e)
  rcases pairwise_dir hax hcx hne with hdir | hdir
  · have hfa : ∀ i : I, modeF n e (mid (f i) m g e (Nat.pred n) z v) a c (dfc d d' l (wst d l v) a c) (dfc d d' l (wst d l v) c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
      intro i
      obtain ⟨hh, ho, hnd⟩ := hI i
      rw [nodeO_eq] at hnd
      exact pairO_false (hdir _ (pairsC_false hnd) hh) ho
    obtain ⟨z', r, h1', h2', h3'⟩ := gate_family X hs hm hk hd hn hSe hb_bi hl ha hc hfa
    exact ⟨z', r, h1', h2', fun w hw => (h3' w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · have hfc : ∀ i : I, modeF n e (mid (f i) m g e (Nat.pred n) z v) c a (dfc d d' l (wst d l v) c a) (dfc d d' l (wst d l v) a c) (opW d' c a).s (opW d' c a).a (opW d' c a).b = false := by
      intro i
      obtain ⟨hh, ho, hnd⟩ := hI i
      rw [nodeO_eq] at hnd
      exact pairO_false (hdir _ (pairsC_false hnd) (by rw [Nat.add_comm]; exact hh)) ho
    obtain ⟨z', r, h1', h2', h3'⟩ := gate_family X hs hm hk hd hn hSe hb_bi.symm hl hc ha hfc
    exact ⟨z', r, h1', h2', fun w hw => (h3' w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mvC_sound_family (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (hB : ∀ r < MM, ∃ H2 Hn Hp p2n, hb H2 r = true ∧ mvC H2 Hn Hp p2n F l m g k t z v y = false)
    (hU1 : ∀ rn < MM, ∀ rp < MM, ∃ H2 Hn Hp p2n, hb Hn rn = true ∧ hb Hp rp = true ∧ mvC H2 Hn Hp p2n F l m g k t z v y = false)
    (hU2 : ∀ rn < MM, ∃ H2 Hn Hp p2n, hb Hn rn = true ∧ Nat.beq p2n 1 = true ∧ mvC H2 Hn Hp p2n F l m g k t z v y = false) :
    ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw; rcases hr w hw with ⟨_, h⟩ | h; exacts [Or.inl h, hv w h]
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw; rcases hr w hw with h | h; exacts [Or.inl (by rw [h]; rfl), hv w h]
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb_bi, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb_bi, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb_bi, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨H2, Hn, Hp, p2n, hh, hmv⟩ := hB ((a + b) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hh
    have hA := (mvC_false H2 Hn Hp p2n F l m g (k + 1) t z v y hmv).1 (hb_ne_zero hh)
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb_bi hl hy) hb_bi hl (fun h xs hp a' c' ha hc hax hcy hxs => by
      subst hxs
      refine pairsNC_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_ (by change hb H2 (a'.s + c'.s) = true; rw [hax, hcy]; exact hh)
      · intro e; exact hb_bi.1 (by rw [← hax, ← hcy]; exact congrArg PEqualNP.Outside.L_meta_136366.X.s e)
      · by_contra hc'; push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb_bi
        have h1 := (hcod a' ha).resolve_left hc'.1; have h2 := (hcod c' hc).resolve_left hc'.2
        rw [← hax, ← hcy] at hal; exact hR _ _ _ (by rw [← h1]; exact hc'.1) (by rw [← h2]; exact hc'.2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb_bi.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb_bi.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    obtain ⟨H2, Hn, Hp, p2n, hhn, hhp, hmv⟩ := hU1 (wa.s % MM) (Nat.mod_lt _ (by decide)) (c % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hhn hhp
    have h2 := (mvC_false H2 Hn Hp p2n F l m g (k + 2) (t0 + 1) z v y hmv).2 (hb_ne_zero hhn) t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) (fw_mem hwa hhn) h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [hb_ne_zero hhp, Bool.not_false, Bool.cond_true, Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb_bi hl hy1) hb_bi hl (fun h xs hp a' c' ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsPC_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb_bi.1 (by rw [← hcy, ← e]; rfl)) (by change hb Hp c'.s = true; rw [hcy]; exact hhp))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb_bi.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb_bi.live hl; have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    obtain ⟨H2, Hn, Hp, p2n, hhn, hp2, hmv⟩ := hU2 (wa.s % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hhn
    have h2 := (mvC_false H2 Hn Hp p2n F l m g (k + 3) (t0 + 2) z v y hmv).2 (hb_ne_zero hhn) (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) (fw_mem hwa hhn) h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [hp2, Bool.cond_true, Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb_bi hl hy2) hb_bi hl (fun h xs hp a' c' ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb_bi.min hl hm2.2)
lemma topS_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List Sh}
    (hM2 : ∀ r < MM, ∃ p ∈ M, hb p.h2 r = true) (hMn : ∀ r < MM, ∃ p ∈ M, hb p.hn2 r = true)
    (h : ∀ p ∈ M, topS l m g K p.h2 p.hn2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mvC p.h2 p.hn2 FF 1 (look l m g K) l m g k t z v y) true
        (Bool.rec (motive := fun _ => Bool) false
          (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.h2 h (fs xs)))
          (!Nat.beq p.h2 0))) = false := by
    intro p hp
    have hp' := h p hp; unfold topS at hp'; rw [bR, pos_eq] at hp'
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at hp'; simp at hp'
    | false =>
      rw [h0, Bool.cond_false] at hp'
      refine ⟨?_, hp'⟩; by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  obtain ⟨p0, hp0, _⟩ := hM2 0 (by decide)
  have hlen := (un p0 hp0).1
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb_bi, hl1⟩
  · refine mvC_sound_family X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen ?_ ?_ ?_ k' hk ⟨hlR, hmin.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
    · intro r hr; obtain ⟨p, hpM, hh⟩ := hM2 r hr; exact ⟨p.h2, p.hn2, FF, 1, hh, (or_false' X (un2 p hpM)).2⟩
    · intro rn hrn rp _; obtain ⟨p, hpM, hh⟩ := hMn rn hrn; exact ⟨p.h2, p.hn2, FF, 1, hh, hb_FF rp, (or_false' X (un2 p hpM)).2⟩
    · intro rn hrn; obtain ⟨p, hpM, hh⟩ := hMn rn hrn; exact ⟨p.h2, p.hn2, FF, 1, hh, rfl, (or_false' X (un2 p hpM)).2⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨p, hpM, hh⟩ := hM2 ((a + b) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hh
    have hbin := (or_false' X (un2 p hpM)).1
    rw [bR, hb_ne_zero hh, Bool.not_false, Bool.cond_true] at hbin
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb_bi.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb_bi.sub.2.1
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb_bi hl1 hyk) hb_bi hl1 (fun h xs hp a' c' ha' hc' hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha' hwa hax, hs.rep.inj hc' hwb hcy]
      have hpw := pairsC_false hp
      have : Std.Symm (fun x y : PEqualNP.Outside.L_meta_136366.X => hb p.h2 (x.s + y.s) = true → (h x y = false ∨ h y x = false)) :=
        ⟨fun x y f e => (f (by rw [Nat.add_comm]; exact e)).symm⟩
      exact (hpw.imp (S := fun x y => hb p.h2 (x.s + y.s) = true → (h x y = false ∨ h y x = false)) fun f e => Or.inl (f e)).forall
        (fs_mem (List.mem_map_of_mem hwa) (by change wa.r ≠ 0; rw [hcod wa hwa]; exact ha))
        (fs_mem (List.mem_map_of_mem hwb) (by change wb.r ≠ 0; rw [hcod wb hwb]; exact hb'))
        (fun e => hb_bi.1 (congrArg PEqualNP.Outside.L_meta_136366.X.s e)) hh) hbin
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne; refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb_bi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
    refine look1_sound X hR hR2 K k t z' r S1 hf hst (fun w hw => (hmem w hw).elim (fun ⟨e1, e2⟩ => by rw [e1, e2, hfr]) (hcod w)) k0 (by simpa using hk) hl1 ?_
    intro q hq hs'
    refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb_bi.sub.1)) (Or.inl (Or.inr hb_bi.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
    rintro x ((hx | hx) | hx)
    · exact Or.inr (Or.inl (Or.inl hx))
    · have hx' := hb_bi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
    · exact Or.inr (Or.inr hx)
lemma topC2_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List Sh}
    (hM : mFull2 M = true) (h : ∀ p ∈ M, topC2 l m g K p k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull2, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hM
  obtain ⟨hMB, hMN⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (mvC (bif Nat.beq p.p2n 1 then FF else 0) p.hn1 p.hp1 p.p2n (look l m g K) l m g k t z v y) true
        (Bool.rec (motive := fun _ => Bool) false
          (nodeO p.op (topS l m g K p.h2 p.hn2 (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.h1 h (fs xs)))
          (!Nat.beq p.h1 0))) = false := by
    intro p hp
    have hp' := h p hp; unfold topC2 at hp'; rw [bR, pos_eq] at hp'
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at hp'; simp at hp'
    | false =>
      rw [h0, Bool.cond_false] at hp'
      refine ⟨?_, hp'⟩; by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hex2n : ∃ p ∈ M, Nat.beq p.p2n 1 = true := by
    have h0 := hMN 0 (by decide)
    rw [Bool.or_eq_true] at h0
    rcases h0 with h0 | h0
    · obtain ⟨p, hpM, hh⟩ := List.any_eq_true.1 h0
      simp only [Bool.and_eq_true] at hh; exact ⟨p, hpM, hh.2⟩
    · simp only [Bool.and_eq_true] at h0
      obtain ⟨p, hpM, hh⟩ := List.any_eq_true.1 h0.2
      exact ⟨p, List.mem_of_mem_filter hpM, hh⟩
  obtain ⟨p0, hp0, hp0_2n⟩ := hex2n
  have hlen := (un p0 hp0).1
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb_bi, hl1⟩
  · refine mvC_sound_family X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen ?_ ?_ ?_ k' hk ⟨hlR, hmin.2⟩ (hyk.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
    · intro r _
      exact ⟨bif Nat.beq p0.p2n 1 then FF else 0, p0.hn1, p0.hp1, p0.p2n, by rw [hp0_2n]; exact hb_FF r, (or_false' X (un2 p0 hp0)).2⟩
    · intro rn hrn rp hrp
      have h0 := hMN rn hrn; rw [Bool.or_eq_true] at h0
      rcases h0 with h0 | h0
      · obtain ⟨p, hpM, hh⟩ := List.any_eq_true.1 h0
        simp only [Bool.and_eq_true] at hh
        have hfp := Nat.eq_of_beq_eq_true hh.1.2
        exact ⟨_, p.hn1, p.hp1, p.p2n, hh.1.1, by rw [hfp]; exact hb_FF rp, (or_false' X (un2 p hpM)).2⟩
      · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h0
        obtain ⟨p, hpM, hhp⟩ := List.any_eq_true.1 (h0.1 rp hrp)
        rw [List.mem_filter] at hpM
        exact ⟨_, p.hn1, p.hp1, p.p2n, hpM.2, hhp, (or_false' X (un2 p hpM.1)).2⟩
    · intro rn hrn
      have h0 := hMN rn hrn; rw [Bool.or_eq_true] at h0
      rcases h0 with h0 | h0
      · obtain ⟨p, hpM, hh⟩ := List.any_eq_true.1 h0
        simp only [Bool.and_eq_true] at hh
        exact ⟨_, p.hn1, p.hp1, p.p2n, hh.1.1, hh.2, (or_false' X (un2 p hpM)).2⟩
      · simp only [Bool.and_eq_true] at h0
        obtain ⟨p, hpM, hh⟩ := List.any_eq_true.1 h0.2
        rw [List.mem_filter] at hpM
        exact ⟨_, p.hn1, p.hp1, p.p2n, hpM.2, hh, (or_false' X (un2 p hpM.1)).2⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    set r1 := (a + b) % MM
    set Ms := M.filter (fun p => hb p.h1 r1 && opOk p.op d)
    have hcov : (∀ r2 < MM, ∃ p ∈ Ms, hb p.h2 r2 = true) ∧ (∀ r2 < MM, ∃ p ∈ Ms, hb p.hn2 r2 = true) := by
      have hd_mem : d ∈ [false, true] := by cases d <;> simp
      have h0 := hMB r1 (Nat.mod_lt _ (by decide)) d hd_mem
      rw [Bool.or_eq_true] at h0
      rcases h0 with h0 | h0
      · obtain ⟨p, hpM, hh⟩ := List.any_eq_true.1 h0
        simp only [Bool.and_eq_true] at hh
        have hpMs : p ∈ Ms := List.mem_filter.2 ⟨hpM, by simp [hh.1.1.1, hh.1.1.2]⟩
        have e2 := Nat.eq_of_beq_eq_true hh.1.2
        have en := Nat.eq_of_beq_eq_true hh.2
        exact ⟨fun r2 _ => ⟨p, hpMs, by rw [e2]; exact hb_FF r2⟩, fun r2 _ => ⟨p, hpMs, by rw [en]; exact hb_FF r2⟩⟩
      · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h0
        exact ⟨fun r2 hr2 => List.any_eq_true.1 (h0.1 r2 hr2), fun r2 hr2 => List.any_eq_true.1 (h0.2 r2 hr2)⟩
    obtain ⟨z', r, hfs, hst, hmem⟩ := nodeO_bi_family (I := {p : Sh // p ∈ Ms})
      (f := fun p => topS l m g K p.1.h2 p.1.hn2 k t) (opM := fun p => p.1.op) (h1 := fun p => p.1.h1)
      X hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb_bi hl1 hyk) hb_bi hl1
      (fun w hw e => by rw [hcod w hw, e]; exact ha) (fun w hw e => by rw [hcod w hw, e]; exact hb') (fun ⟨p, hpMs⟩ => by
        rw [List.mem_filter, Bool.and_eq_true] at hpMs
        have hh1 : hb p.h1 (a + b) = true := by rw [hb_mod]; exact hpMs.2.1
        have hbin := (or_false' X (un2 p hpMs.1)).1
        rw [bR, hb_ne_zero hh1, Bool.not_false, Bool.cond_true] at hbin
        exact ⟨hh1, hpMs.2.2, hbin⟩)
    have hfr : R (op d a b) = 0 := by
      by_contra hne; refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb_bi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl (Or.inl hne), Or.inl (Or.inr hx')]
    refine topS_sound X hR hR2 hcov.1 hcov.2 (fun p hpMs => hfs ⟨p, hpMs⟩) hst
      (fun w hw => (hmem w hw).elim (fun ⟨e1, e2⟩ => by rw [e1, e2, hfr]) (hcod w)) (by simpa using hk) hl1 ?_
    intro q hq hs'
    refine hmW (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb_bi.sub.1)) (Or.inl (Or.inr hb_bi.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
    rintro x ((hx | hx) | hx)
    · exact Or.inr (Or.inl (Or.inl hx))
    · have hx' := hb_bi.sub.2.2 hx; simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'; exacts [Or.inl rfl, Or.inr (Or.inl (Or.inr hx'))]
    · exact Or.inr (Or.inr hx)
end sound
theorem imp_of2 {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : ∀ e ∈ Q, L ≤ e.2 + 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : ∀ t < L, ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 E Q Z (L - 1) t p = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx); exacts [hS hx, Or.inr hx]
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl; exacts [absurd hx h0, absurd hx h1]
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he; obtain ⟨⟨a, b⟩, c⟩ := hp2 e he; exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs; have h3 := (hproj e he).1; rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc; push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx; obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]; exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx; obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw; obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z); rw [RZ, ite_eq_left_iff.2 fun h => absurd this h]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj; rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj; have h3 := hproj _ e2; rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]; refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j hj => by have := hL _ (hPget j hj).2; omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]; intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli; right; rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2; obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1; have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC2 (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM; simp only [chk2, frc_eq, frcSh_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    unfold startv2 at h3
    simp only [hhas, hble] at h3
    exact child_sound X (f := fun z r => topC2 (lz Z) (mz Z) _ (L - 1) p (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC2_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs; rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx); exacts [Or.inl hx, Or.inl (hSW hx), Or.inr hx]
def rt3_0 : List (ℕ × ℕ) := [(14, 10)]
def rt3_1 : List (ℕ × ℕ) := [(22, 9), (25, 9), (26, 10), (28, 10), (35, 9), (37, 9), (38, 8), (41, 9), (42, 10)]
def rt3_2 : List (ℕ × ℕ) := [(44, 10), (49, 9), (50, 9), (52, 9)]
def rt3_3 : List (ℕ × ℕ) := [(56, 11)]
def rt3_4 : List (ℕ × ℕ) := [(67, 10), (69, 9), (70, 9), (73, 8), (74, 10), (76, 9), (81, 8), (82, 10), (84, 9), (88, 8), (97, 6), (98, 8), (100, 7), (104, 8), (112, 8), (131, 9), (133, 9), (134, 8), (137, 9)]
def rt3_5 : List (ℕ × ℕ) := [(138, 10), (140, 10), (145, 8), (146, 8), (148, 8), (152, 9), (161, 6), (162, 7), (164, 7), (168, 9), (176, 8), (193, 7), (194, 9), (196, 8), (200, 9), (208, 8), (224, 6), (259, 9), (261, 10), (262, 8), (265, 8), (266, 9), (268, 9), (273, 8), (274, 8), (276, 8), (280, 8), (289, 7), (290, 7), (292, 7), (296, 8), (304, 8)]
def rt3_6 : List (ℕ × ℕ) := [(321, 8), (322, 10), (324, 9), (328, 8), (336, 8), (352, 7), (385, 8), (386, 8), (388, 8), (392, 10), (400, 8), (416, 7), (448, 9), (515, 8), (517, 9), (518, 8), (521, 7), (522, 8), (524, 9), (529, 8), (530, 9), (532, 10), (536, 8), (545, 6), (546, 7), (548, 8), (552, 8), (560, 9), (577, 5), (578, 7), (580, 7), (584, 6)]
def rt3_7 : List (ℕ × ℕ) := [(592, 7), (608, 5), (641, 5), (642, 6), (644, 7), (648, 7), (656, 7), (672, 5), (704, 5), (769, 7), (770, 7), (772, 8), (776, 7), (784, 8), (800, 7), (832, 7), (896, 7)]
def rt3h_7 : List (ℕ × ℕ) := [(7, 12)]
def rt3h_11 : List (ℕ × ℕ) := [(11, 11)]
def rt3h_13 : List (ℕ × ℕ) := [(13, 11)]
def rt3h_19 : List (ℕ × ℕ) := [(19, 11)]
def rt3h_21 : List (ℕ × ℕ) := [(21, 11)]
def rt3 : List (ℕ × ℕ) := rt3_0 ++ (rt3_1 ++ (rt3_2 ++ (rt3_3 ++ (rt3_4 ++ (rt3_5 ++ (rt3_6 ++ (rt3_7 ++ (rt3h_7 ++ (rt3h_11 ++ (rt3h_13 ++ (rt3h_19 ++ (rt3h_21))))))))))))
def rt2_0 : List (ℕ × ℕ) := [(3, 13), (5, 13), (6, 12), (9, 12), (17, 12), (18, 12), (20, 12), (24, 12), (33, 10), (34, 11), (36, 11), (40, 12), (48, 12), (65, 10), (66, 12), (68, 11), (72, 11), (80, 11), (96, 9), (129, 10), (130, 11), (132, 11), (136, 12), (144, 11), (160, 9), (192, 10), (257, 11), (258, 11), (260, 11), (264, 11), (272, 11), (288, 10)]
def rt2_1 : List (ℕ × ℕ) := [(320, 11), (384, 11), (513, 9), (514, 10), (516, 11), (520, 10), (528, 11), (544, 9), (576, 8), (640, 8), (768, 10)]
def rt2h_10 : List (ℕ × ℕ) := [(10, 13)]
def rt2h_12 : List (ℕ × ℕ) := [(12, 13)]
def rt2 : List (ℕ × ℕ) := rt2_0 ++ (rt2_1 ++ (rt2h_10 ++ (rt2h_12)))
def rt1_0 : List (ℕ × ℕ) := [(1, 14), (32, 13), (64, 13), (128, 13), (512, 12)]
def rt1h_2 : List (ℕ × ℕ) := [(2, 15)]
def rt1h_4 : List (ℕ × ℕ) := [(4, 15)]
def rt1h_8 : List (ℕ × ℕ) := [(8, 15)]
def rt1h_16 : List (ℕ × ℕ) := [(16, 15)]
def rt1h_256 : List (ℕ × ℕ) := [(256, 14)]
def rt1 : List (ℕ × ℕ) := rt1_0 ++ (rt1h_2 ++ (rt1h_4 ++ (rt1h_8 ++ (rt1h_16 ++ (rt1h_256)))))
def q0 : List (ℕ × ℕ) := []
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt23 : List (ℕ × ℕ) := rt2 ++ rt3
def rt : List (ℕ × ℕ) := rt1 ++ rt2 ++ rt3
def rootPins : List ℕ := [2, 4, 8, 16, 1, 256, 32, 64, 128, 512, 40, 48, 66, 136, 34, 36, 68, 72, 80, 130, 132, 144, 257, 320, 384, 516, 528, 33, 65, 129, 192, 288, 514, 520, 768, 96, 160, 513, 544, 576, 640, 67, 261, 322, 392, 35, 37, 41, 49, 69, 131, 133, 137, 168, 194, 200, 259, 324, 448, 517, 524, 530, 560, 73, 81, 98, 104, 112, 145, 176, 196, 208, 296, 304, 321, 328, 336, 385, 386, 400, 515, 529, 548, 552, 772, 784, 100, 162, 164, 193, 289, 290, 292, 352, 416, 521, 546, 578, 580, 592, 644, 648, 769, 770, 776, 800, 832, 896, 545]
def rtR : List (ℕ × ℕ) := rt.filter (fun e => rootPins.contains e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma singI {E : List (ℕ × ℕ)} {Z L : ℕ} (h : Imp E Z L) : ∀ e ∈ [(Z, L)], Imp E e.1 e.2 := by
  intro e he; simp only [List.mem_singleton] at he; subst he; exact h
lemma imp_tsZ {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : Q.all (fun x => Nat.ble L (x.2 + 16)) = true) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L :=
  imp_of hE hp (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 hL x hx)) hI (Or.inr h)
lemma oneZ {E Q : List (ℕ × ℕ)} {Z K t : ℕ} (h : chk E Q Z K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
def shFull : Sh := ⟨FF, 2, FF, FF, FF, FF, 1⟩
def k1 (r : ℕ) : ℕ := Nat.shiftLeft 1 r
def b4 (a b c d : ℕ) : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft a 64) b) 64) c) 64) d
def sB (h1 op h2 hn2 : ℕ) : Sh := ⟨h1, op, h2, hn2, 0, 0, 0⟩
def sN (hn1 hp1 p2n : ℕ) : Sh := ⟨0, 2, 0, 0, hn1, hp1, p2n⟩
def sF (h1 op : ℕ) : Sh := ⟨h1, op, FF, FF, 0, 0, 0⟩
def u0 := b4 0x0 0x0 0x1000000000 0x200000
def u1 := b4 0x7bffff6f7fff 0xdffffffbf6ffffdd 0xffffffafffffd9ff 0xfffbffffeedbffff
def u2 := b4 0x40000000000 0x0 0x4000000000 0x4000000000000
def u3 := b4 0x0 0x8000000 0x400 0x800000040000
def u4 := b4 0x8000 0x400000022 0x0 0x0
def u5 := b4 0x900000 0x2000000001000000 0x0 0x10000000
def u6 := b4 0x7bffff6f7fff 0xdffffffbf6ffffdd 0xffffffbffffffbff 0xfffb7fffeffbffff
def u7 := b4 0x40000908000 0x2000000409000022 0x5000002600 0x4800011040000
def u8 := b4 0x7bffff6f7fff 0xdffffffbf6ffffdd 0xffffffafffffd9ff 0xfffb7fffeefbffff
def u9 := b4 0x440000000010 0x20000000000 0x2400000000000 0x4004000
def u10 := b4 0x3bffffffffef 0xfffffdffffffffff 0xfffdbfffffffffff 0xfffffffffbffbfff
def u11 := b4 0x40100000040 0x0 0x100022c000000 0x8400000000080
def u12 := b4 0x7bfeffffffbf 0xffffffffffffffff 0xfffefffdd3ffffff 0xfff7bfffffffff7f
def u13 := b4 0x200000000 0x100104200000000 0x10000000 0x8000000001000
def u14 := b4 0x7ffdffffffff 0xfeffefbdffffffff 0xffffffffefffffff 0xfff7ffffffffefff
def u15 := b4 0x8402000000 0x48000 0x2000020220000000 0x2000800a0000
def u16 := b4 0x7f7bfdffffff 0xfffffffffffb7fff 0xdffffdfddfffffff 0xffffdfff7ff5ffff
def u17 := b4 0x0 0x80 0x400400000 0x1000
def u18 := b4 0x4000000000 0x1000002000000020 0x80000000020000 0x800000004000000
def u19 := b4 0x7fbfffffffff 0xefffffdfffffff5f 0xff7ffffbffbdffff 0xf7fffffffbffefff
def u20 := b4 0x4000000000 0x10000021000000a1 0x84000420420040 0xc00004005001000
def u21 := b4 0x7fbfffffffff 0xefffffdeffffff5e 0xff7bfffbdfbdffbf 0xf3ffffbffaffefff
def u22 := b4 0x200000000 0x200 0x0 0x8000000000
def u23 := b4 0x80 0x800 0x100000000002042 0x2000400000000000
def u24 := b4 0x7ffdffffff7f 0xfffffffffffff5ff 0xfeffffffffffdfbd 0xdfffbf7fffffffff
def u25 := b4 0x200000080 0x10000a01 0x102000000202052 0x2020408000000008
def u26 := b4 0x7ffdffffff7f 0xffffffffeffff5fe 0xfefdffffffdfdfad 0xdfdfbf7ffffffff7
def u27 := b4 0x0 0x1000 0x20000200 0x10000
def u28 := b4 0xa0000008000 0x1000000100000000 0x800000000000000 0x2000020000000000
def u29 := b4 0x75ffffff7fff 0xeffffffeffffefff 0xf7ffffffdffffdff 0xdffffdfffffeffff
def u30 := b4 0xa0000000000 0x1000000000201000 0x0 0x20000010000
def u31 := b4 0x75ffffffffff 0xefffffffffdfefff 0xffffffffffffffff 0xfffffdfffffeffff
def u32 := b4 0x20000000000 0x1000000100200000 0x20000000 0x10000
def u33 := b4 0x80000001000 0x10000220 0x20400000200 0x1002020000000000
def u34 := b4 0x75ffffffefff 0xeffffffeefdffddf 0xfffffdfbdffffdff 0xeffdfdfffffeffff
def u35 := b4 0x20000000000 0x1000000100001000 0x200 0x0
def u36 := b4 0x80000000000 0x10200000 0x20000000 0x2000020000010000
def u37 := b4 0x75ffffffffff 0xeffffffeefdfefff 0xffffffffdffffdff 0xdffffdfffffeffff
def u38 := b4 0x80000000000 0x201000 0x800000 0x10000
def u39 := b4 0x77ffffffffff 0xffffffffffdfefff 0xffffffffff7fffff 0xfffffffffffeffff
def u40 := b4 0x0 0x1000000000201000 0x60000000 0x20000010000
def u41 := b4 0x7fffffffffff 0xefffffffffdfefff 0xffffffff9fffffff 0xfffffdfffffeffff
def u42 := b4 0x75ffffffffff 0xeffffffeffdfefff 0xffffffffdffffdff 0xdffffdfffffeffff
def u43 := b4 0x0 0x1000000000001000 0x0 0x10000
def u44 := b4 0x80000000000 0x200000 0x20000200 0x0
def u45 := b4 0x8000 0x1000000000001000 0x800008020000200 0x10000
def u46 := b4 0x7fffffff7fff 0xefffffffffffefff 0xf7ffff7fdffffdff 0xfffffffffffeffff
def u47 := b4 0xa0000020000 0x1020400100201100 0x2000000020000200 0x20000210000
def u48 := b4 0x75fffffdffff 0xefdfbffeffdfeeff 0xdfffffffdffffdff 0xfffffdffffdeffff
def u49 := b4 0x80000001000 0x1000000110201220 0x20420000000 0x1002020000010000
def u50 := b4 0x77ffffffefff 0xeffffffeefdfeddf 0xfffffdfbdfffffff 0xeffdfdfffffeffff
def u51 := b4 0x0 0x1000000000201000 0x200 0x20000010000
def u52 := b4 0x7fffffffffff 0xefffffffffdfefff 0xfffffffffffffdff 0xfffffdfffffeffff
def u53 := b4 0xa0810000000 0x1000080000201000 0x20800208 0x10000
def u54 := b4 0x75f7efffffff 0xeffff7ffffdfefff 0xffffffffdf7ffdf7 0xfffffffffffeffff
def u55 := b4 0x75ffffffffff 0xeffffffeefdfefff 0xffffffffdffffdff 0xdffffffffffeffff
def u56 := b4 0x0 0x10000000 0x0 0x2000000000000000
def u57 := b4 0x20000000000 0x100000000 0x0 0x0
def u58 := b4 0x0 0x0 0x200 0x10000
def u59 := b4 0x80000000000 0x1000000000201000 0x20000000 0x0
def u60 := b4 0x8000 0x0 0x800008020000200 0x110000001010000
def u61 := b4 0x7fffffff7fff 0xffffffffffffffff 0xf7ffff7fdffffdff 0xfeeffffffefeffff
def u62 := b4 0x0 0x10000000 0x20000000 0x0
def u63 := b4 0x0 0x100001000 0x0 0x0
def u64 := b4 0x20000000000 0x1000000000000000 0x0 0x0
def u65 := b4 0x80000000000 0x0 0x0 0x2000000000000000
def u66 := b4 0x75ffffffffff 0xeffffffeefdfefff 0xffffffffdfffffff 0xdffffffffffeffff
def u67 := b4 0x0 0x200000 0x0 0x10000
def u68 := b4 0x0 0x800000000000 0x10000 0x2000
def u69 := b4 0x7fffffffffff 0xffff7fffffffffff 0xfffffffffffeffff 0xffffffffffffdfff
def u70 := b4 0x80000000000 0x1000000000201000 0x20000200 0x2000000000010000
def u71 := b4 0x77ffffffffff 0xefffffffffdfefff 0xffffffffdffffdff 0xdffffffffffeffff
def u72 := b4 0x0 0x800000000000 0x0 0x1000000000000000
def u73 := b4 0x0 0x0 0x10000 0x2000
def u74 := b4 0x7fffffffffff 0xffff7fffffffffff 0xfffffffffffeffff 0xefffffffffffdfff
def u75 := b4 0x8000000 0x1000000001000000 0x0 0x2000010002000400
def u76 := b4 0x7ffff7ffffff 0xeffffffffeffffff 0xffffffffffffffff 0xdffffefffdfffbff
def u77 := b4 0x40108000010 0x2200000801000000 0x80000001000 0x2000000000002000
def u78 := b4 0x7bfef7ffffef 0xddfffff7feffffff 0xfffff7ffffffefff 0xdfffffffffffdfff
def u79 := b4 0x20008000000 0x3000000001000000 0x1000 0x10000002000
def u80 := b4 0x7dfff7ffffff 0xcffffffffeffffff 0xffffffffffffefff 0xfffffeffffffdfff
def u81 := b4 0x24000000 0x2000000000801100 0x200080000200000 0x2000010002002000
def u82 := b4 0x7fffdbffffff 0xdfffffffff7feeff 0xfdfff7ffffdfffff 0xdffffefffdffdfff
def u83 := b4 0x20008000000 0x2000100001000000 0x80000001000 0x2000000002002000
def u84 := b4 0x7dfff7ffffff 0xdfffeffffeffffff 0xfffff7ffffffefff 0xdffffffffdffdfff
def u85 := b4 0x60008000000 0x2200000000000000 0x80000000000 0x2000000002000000
def u86 := b4 0x79fff7ffffff 0xddffffffffffffff 0xfffff7ffffffffff 0xdffffffffdffffff
def u87 := b4 0x61000000040 0x2240000401040000 0x1000 0x2000010000002000
def u88 := b4 0x79efffffffbf 0xddbffffbfefbffff 0xffffffffffffefff 0xdffffeffffffdfff
def u89 := b4 0x79ffd7ffffff 0xcdfffffffeffefff 0xfffff7ffffffefff 0xdffffefffdffdfff
def u90 := b4 0x20000000 0x1000 0x0 0x0
def u91 := b4 0x0 0x1000000000000000 0x80000000000 0x0
def u92 := b4 0x20000000000 0x0 0x0 0x10002000000
def u93 := b4 0x40008000000 0x2000000001000000 0x1000 0x2000000000000000
def u94 := b4 0x20008000000 0x1000000001000000 0x400080008000080 0x2080080002000400
def u95 := b4 0x7dfff7ffffff 0xeffffffffeffffff 0xfbfff7fff7ffff7f 0xdf7ff7fffdfffbff
def u96 := b4 0x60208000000 0x2200000041008001 0x1080010001001 0x2000000002002000
def u97 := b4 0x79fdf7ffffff 0xddffffffbeff7ffe 0xfffef7ffefffeffe 0xdffffffffdffdfff
def u98 := b4 0x20000000 0x0 0x0 0x2000
def u99 := b4 0x0 0x200000000000000 0x0 0x10000000
def u100 := b4 0x79ffd7ffffff 0xcdfffffffeffffff 0xfffff7ffffffefff 0xdffffeffedffdfff
def u101 := b4 0x0 0x1000000000000000 0x0 0x2000000
def u102 := b4 0x20000000000 0x0 0x80000000000 0x10000000000
def u103 := b4 0x0 0x2000000001000000 0x0 0x2000000000000000
def u104 := b4 0x20008000000 0x1200000001000000 0x400080008000080 0x2080080002002400
def u105 := b4 0x7dfff7ffffff 0xedfffffffeffffff 0xfbfff7fff7ffff7f 0xdf7ff7fffdffdbff
def u106 := b4 0x79fff7ffffff 0xddfffffffeffefff 0xfffff7ffffffefff 0xdffffeffedffdfff
def u107 := b4 0x0 0x1000 0x0 0x12000000
def u108 := b4 0x20000000000 0x200000000000000 0x0 0x0
def u109 := b4 0x0 0x1000000 0x0 0x2000
def u110 := b4 0x0 0x0 0x1000 0x2000000000000000
def u111 := b4 0x40000000000 0x0 0x0 0x10000000000
def u112 := b4 0x8000000 0x0 0x80000000000 0x0
def u113 := b4 0x4000000 0x0 0x0 0x2000400000008000
def u114 := b4 0x7ffffbffffff 0xffffffffffffffff 0xffffffffffffffff 0xdfffbfffffff7fff
def u115 := b4 0x60008000000 0x3000000001000000 0x80000000000 0x2000010002000000
def u116 := b4 0x79fff7ffffff 0xcffffffffeffffff 0xfffff7ffffffffff 0xdffffefffdffffff
def u117 := b4 0x4000000 0x0 0x0 0x8000
def u118 := b4 0x0 0x1000101000100000 0x148000000000 0xd0080
def u119 := b4 0x7fffffffffff 0xefffefefffefffff 0xffffeb7fffffffff 0xfffffffffff2ff7f
def u120 := b4 0x614000000000 0x100000 0x0 0x4040004100041000
def u121 := b4 0x1ebfffffffff 0xffffffffffefffff 0xffffffffffffffff 0xbfbfffbefffbefff
def u122 := b4 0x3ebfffffffff 0xbfffbeffff7f7fff 0xffffffdfff5bfbff 0xfffffffefffa7f7d
def u123 := b4 0x0 0x8000 0x0 0x40000
def u124 := b4 0x0 0x10000000000 0x40000 0x0
def u125 := b4 0x4000000000 0x0 0x200000 0x0
def u126 := b4 0x400000000000 0x0 0x0 0x8000
def u127 := b4 0x0 0x0 0x2000000000 0x80
def u128 := b4 0x0 0x4000000000000000 0x400 0x2
def u129 := b4 0x10000000000 0x400000800000 0x800000 0x0
def u130 := b4 0x3ebfffffffff 0xbfffbeffff7f7fff 0xffffffdfff5bfbff 0xfffffffefffa7f7f
def u131 := b4 0x0 0x10000000000 0x0 0x40000
def u132 := b4 0x400000000000 0x8000 0x2000000000 0x0
def u133 := b4 0x4000000000 0x800000 0x200000 0x0
def u134 := b4 0x0 0x0 0x40000 0x8080
def u135 := b4 0x10000000000 0x4000400000000000 0x800400 0x0
def u136 := b4 0x0 0x10000000000 0x400 0x100000000
def u137 := b4 0x0 0x1000000000000000 0x0 0x10000
def u138 := b4 0x404000000000 0x0 0x2000000000 0x40000
def u139 := b4 0x0 0x4000000000000000 0x240000 0x8080
def u140 := b4 0x3fbfffffffff 0xaffffeffffffffff 0xffffffdfffdbfbff 0xfffffffefffa7f7f
def u141 := b4 0x400000000000 0x20001000000 0x4001400000 0x0
def u142 := b4 0x3fffffffffff 0xfffffdfffeffffff 0xffffffbffebfffff 0xffffffffffffffff
def u143 := b4 0x3fffffffffff 0xfffffffffefeffff 0xfffffffffebfffff 0xffffffffffffffff
def u144 := b4 0x400000000000 0x1010000 0x1400000 0x0
def u145 := b4 0x80000000000 0x0 0x40000020000000 0x4000000000000001
def u146 := b4 0x20104000000 0x8480000000020000 0x822000100040 0x2000200000
def u147 := b4 0x75fefbffffff 0x7b7ffffffffdffff 0xffbf7ddfdfefffbf 0xbfffffdfffdffffe
def u148 := b4 0x20000000002 0x200000400010180 0x40000020400000 0x18003000300010
def u149 := b4 0x7dfffffffffd 0xfdfffffbfffefe7f 0xffbfffffdfbfffff 0xffe7ffcfffcfffef
def u150 := b4 0x28000000000 0x80002050 0x40000020404040 0x4011200200020000
def u151 := b4 0x7d7fffffffff 0xffffffff7fffdfaf 0xffbfffffdfbfbfbf 0xbfeedffdfffdffff
def u152 := b4 0x1000000 0x200010100000040 0x40000021404040 0x6000200000200000
def u153 := b4 0x7ffffeffffff 0xfdfffefeffffffbf 0xffbfffffdebfbfbf 0x9fffdfffffdfffff
def u154 := b4 0x80000000400 0x0 0x20000000 0x4000200000200000
def u155 := b4 0x80800000 0x2400000008100 0x2040000000000000 0x20002
def u156 := b4 0x77ff7f7ffbff 0xfffdbfffffff7eff 0xdfbfffffdfffffff 0xbfffdfffffddfffd
def u157 := b4 0xa0000001400 0x0 0x40000020000000 0x4000000000000000
def u158 := b4 0x8080000000 0x2000000800020 0x4000 0x10210002200200
def u159 := b4 0x757f7fffebff 0xfffdffffff7fffdf 0xffbfffffdfffbfff 0xbfefdefffddffdff
def u160 := b4 0xa0000000000 0x100 0x20000000 0x4010000000000000
def u161 := b4 0x75ffffffffff 0xfffffffffffffeff 0xffffffffdfffffff 0xbfefffffffffffff
def u162 := b4 0x180008080000 0x400040000020800 0x41000000000000 0x4000000000202000
def u163 := b4 0x67fff7f7ffff 0xfbfffbfffffdf7ff 0xffbeffffffffffff 0xbfffffffffdfdfff
def u164 := b4 0x1000000000 0x8000000120000 0x240000000000000 0x4010002000600008
def u165 := b4 0x7fefffffffff 0xfff7ffffffedffff 0xfdbfffffffffffff 0xbfefffdfff9ffff7
def u166 := b4 0x1 0x400002000000000 0x40000020020004 0x4004000000200008
def u167 := b4 0x7ffffffffffe 0xfbffffdfffffffff 0xffbfffffdffdfffb 0xbffbffffffdffff7
def u168 := b4 0x80000000000 0x0 0x40008000000000 0x10000000200000
def u169 := b4 0x20000000100 0x100008000000000 0x800020 0x0
def u170 := b4 0x2000080400 0x800020100 0x400040 0x5000202000000010
def u171 := b4 0x75dffff7faff 0xfeffff77fffdfeff 0xffbfff7fff3fff9f 0xafefdfdfffdfffef
def u172 := b4 0x80000000000 0x0 0x40000820000000 0x0
def u173 := b4 0x80004040 0x0 0x4000100000000000 0x4000000000000000
def u174 := b4 0x2000081400 0x402000000000100 0x404040 0x200000200011
def u175 := b4 0x77df7ff7abbf 0xfbfdfffffffffeff 0xbfbfeff7dfbfbfbf 0xbfffdfffffdfffee
def u176 := b4 0x7d57fbffeafb 0xf9bddff7fffdfebf 0xfffbfdffdfbfbbff 0xffffddddffdfffe7
def u177 := b4 0xa000000100 0x40000000000040 0x20000000000 0x200000
def u178 := b4 0x4000000 0x200000000000 0x400 0x20200000008
def u179 := b4 0x20800001404 0x602000800020100 0x4000020404000 0x202000000010
def u180 := b4 0x2280008040c 0x40 0x44000000400040 0x200008
def u181 := b4 0x7dd7fff7fbf3 0xffffffffffffffbf 0xffbbffffffbfffbf 0xffffffffffdffff7
def u182 := b4 0x4 0x0 0x20000000 0x4010000000000000
def u183 := b4 0x20800000000 0x2100000020100 0x40000000000000 0x200010
def u184 := b4 0x2000080400 0x400000004000040 0xa000400040 0x2000402040002008
def u185 := b4 0x7dd7fff7fbfb 0xfbfdeffffbfdfebf 0xffbfff5fdfbfffbf 0x9fefbfdfbfdfdfe7
def u186 := b4 0x80000000000 0x0 0x40000000000000 0x10000000000000
def u187 := b4 0x400080000000 0x4000000000000000 0x0 0x200000
def u188 := b4 0x0 0x2000 0x400010080000 0x0
def u189 := b4 0x20000000400 0x400000000020100 0x4000 0x2000000000
def u190 := b4 0x35ff7ffffbff 0xbbfffffffffddeff 0xffbfbfffeff7bfff 0xffefffdfffdfffff
def u191 := b4 0x75f7fbf7ebfb 0xf9fdfff7fffdfebf 0xffbbfd5fdfbfbfbf 0xbfefdfdfffdfffe7
def u192 := b4 0x0 0x200000800000000 0x0 0x0
def u193 := b4 0x1000 0x0 0x20000000000 0x0
def u194 := b4 0x80000 0x0 0x2000000000 0x0
def u195 := b4 0x800000000 0x0 0x8000000000 0x0
def u196 := b4 0x4000004 0x0 0x4000000000000 0x0
def u197 := b4 0x20000000400 0x400000000020100 0x0 0x202000200018
def u198 := b4 0x0 0x0 0x20000000 0x4000000000000000
def u199 := b4 0x0 0x0 0x40000000000000 0x10000000000000
def u200 := b4 0x82100001000 0x8080000000020000 0x40800020100000 0x4000000000200001
def u201 := b4 0x77deffffefff 0x7f7ffffffffdffff 0xffbf7fffdfefffff 0xbfffffffffdffffe
def u202 := b4 0x80000000100 0x100008000000000 0x40000020800020 0x1010000000200000
def u203 := b4 0x77fffffffeff 0xfeffff7fffffffff 0xffbfffffdf7fffdf 0xefefffffffdfffff
def u204 := b4 0x80080004040 0x0 0x4040100820000000 0x4010000000000000
def u205 := b4 0x77ff7fffbfbf 0xffffffffffffffff 0xbfbfeff7dfffffff 0xbfefffffffffffff
def u206 := b4 0x88000000100 0x40200000000000 0x400 0x4010020200200008
def u207 := b4 0x777ffffffeff 0xffbfdfffffffffff 0xfffffffffffffbff 0xbfeffdfdffdffff7
def u208 := b4 0x80000000000 0x100004020000 0x40000020000000 0x6010400000000000
def u209 := b4 0x77ffffffffff 0xffffeffffbfdffff 0xffbfffffdfffffff 0x9fefbfffffffffff
def u210 := b4 0x480080000000 0x4000000000002000 0x40400010080000 0x10000000200000
def u211 := b4 0x37ff7fffffff 0xbfffffffffffdfff 0xffbfbfffeff7ffff 0xffefffffffdfffff
def u212 := b4 0x400 0x0 0x20000000000 0x0
def u213 := b4 0x0 0x20000 0x2000000000 0x0
def u214 := b4 0x0 0x400000000000000 0x8000000000 0x0
def u215 := b4 0x800000000 0x0 0x0 0x8
def u216 := b4 0x0 0x0 0x400000 0x2000000000
def u217 := b4 0x80000 0x0 0x0 0x10
def u218 := b4 0x0 0x0 0x40 0x200000000000
def u219 := b4 0x0 0x40 0x4000 0x0
def u220 := b4 0x2000000000 0x800000000 0x0 0x0
def u221 := b4 0x1000 0x2000000000000 0x0 0x0
def u222 := b4 0x75d7fff7ebff 0xfbfdfff7fffdfebf 0xffbffd5fdfbfbfbf 0xbfefdfdfffdfffe7
def u223 := b4 0x0 0x0 0x40000000000000 0x200000
def u224 := b4 0x80000000004 0x0 0x0 0x0
def u225 := b4 0x1000 0x0 0x0 0x10000000000000
def u226 := b4 0x0 0x800000000 0x20000000 0x0
def u227 := b4 0x20000000000 0x0 0x0 0x4000000000000000
def u228 := b4 0x0 0x400000000000000 0x40000000000000 0x0
def u229 := b4 0x400 0x20100 0x0 0x0
def u230 := b4 0x0 0x0 0x4000000000000 0x2000000018
def u231 := b4 0x2000000000 0x0 0x404000 0x200000000000
def u232 := b4 0x800080000 0x2000000000040 0x40 0x0
def u233 := b4 0x75d7fff7ebfb 0xfbfdfff7fffdfebf 0xffbbffffdfbfbfbf 0xbfefdfdfffdfffe7
def u234 := b4 0x7ffffffffffb 0xfff7fffffffbffff 0xfffffffffffffffb 0xfffeff7fffffffff
def u235 := b4 0x4 0x8000000040000 0x4 0x1008000000000
def u236 := b4 0xa0000000400 0x400000000020140 0x40000020400000 0x4010202000200010
def u237 := b4 0x75fffffffbff 0xfbfffffffffdfebf 0xffbfffffdfbfffff 0xbfefdfdfffdfffef
def u238 := b4 0x0 0x400 0x200000000 0x0
def u239 := b4 0x7fffffffffff 0xfff7fffffffbfbff 0xfffffffdfffffffb 0xfffeff7fffffffff
def u240 := b4 0x0 0x8000000040000 0x4 0x1008000000000
def u241 := b4 0x880000 0x80800 0x8000000002008210 0x9080100000000000
def u242 := b4 0x7fffff77ffff 0xfffffffffff7f7ff 0x7ffffffffdff7def 0x6f7fefffffffffff
def u243 := b4 0x40000 0x0 0x0 0x4000000000
def u244 := b4 0x100000000 0x0 0x10000000 0x0
def u245 := b4 0x0 0x2000000000000000 0x0 0x20000400000
def u246 := b4 0x0 0x0 0x1000000000000080 0x40000200000000
def u247 := b4 0x8000 0x0 0x800 0x20080
def u248 := b4 0x7ffefffb7fff 0xdfffffffffffffff 0xefffffffeffff77f 0xffbffdbdffbdff7f
def u249 := b4 0x0 0x0 0x800000000000 0x400000
def u250 := b4 0x0 0x1000000000 0x40000010000000 0x0
def u251 := b4 0x0 0x0 0x40000000 0x20000000000
def u252 := b4 0x100001000 0x80000000000200 0x800 0x1000000
def u253 := b4 0x7ffeffffefff 0xff7fffeffffffdff 0xffbf7fffaffff7ff 0xfffffdfffebfffff
def u254 := b4 0x400008000 0x0 0x0 0x0
def u255 := b4 0x400 0x8000000000800000 0x0 0x0
def u256 := b4 0x0 0x20000000200000 0x80000000 0x0
def u257 := b4 0x0 0x20000 0x200000 0x2000000000000
def u258 := b4 0x1000000000 0x0 0x1000000000000000 0x11000000
def u259 := b4 0x7feaffff7bff 0x7fdfffefff5dffff 0xefff7fff2fdfffff 0xfdfdfdbfeebfffff
def u260 := b4 0x0 0x0 0x800010000000 0x0
def u261 := b4 0x100000000 0x0 0x0 0x4000001000
def u262 := b4 0x7ffaff7ffffb 0xffffffffffeffffd 0xffff7fffafffffff 0xffffffbfffbfefff
def u263 := b4 0x400800004 0x100002 0x40000000 0x400000
def u264 := b4 0x0 0x1000000000 0x0 0x200000000000000
def u265 := b4 0x0 0x0 0x2800000000000 0x0
def u266 := b4 0x400000000 0x2000000000 0x10000000 0x0
def u267 := b4 0x80100000000 0x0 0x40000000 0x0
def u268 := b4 0x8000 0x0 0x800 0x1000000
def u269 := b4 0x0 0x10001 0x40000000000000 0x400000
def u270 := b4 0x77faffff7fff 0xffffffcffffefffe 0xffbd7fffaffff7ff 0xfdffffbffebfffff
def u271 := b4 0x40000000 0x20000000 0x0 0x0
def u272 := b4 0x0 0x0 0x50000000000 0x0
def u273 := b4 0x0 0x0 0x800004 0x0
def u274 := b4 0x0 0x0 0x800 0x24000000000
def u275 := b4 0x7ffebfffffff 0xffffffefdfffffff 0xffff7affaf7ff7fb 0xfffffcbfffbfffef
def u276 := b4 0x8014 0x0 0x0 0x0
def u277 := b4 0x0 0x2000010001000 0x0 0x0
def u278 := b4 0x400000000 0x4 0x200 0x0
def u279 := b4 0x7ffaffff7feb 0xfffdffffefffeffb 0xffffffffaffffdff 0xfdfffdffffbfffff
def u280 := b4 0x8000000 0x0 0x8010000000 0x2000000000
def u281 := b4 0x0 0x0 0x800 0x8000020000000000
def u282 := b4 0x8000 0x0 0x100000 0x400000
def u283 := b4 0x100000000 0x0 0x40000000 0x0
def u284 := b4 0x400000000 0x4000000 0x0 0x800001000000
def u285 := b4 0x7ffaf7ff7fff 0xfffffffffbffffff 0xffffff7fafeff7ff 0x7fff7d9ffebfffff
def u286 := b4 0x8000 0x0 0x10000000 0x0
def u287 := b4 0x40000000000 0x0 0x800 0x1000000
def u288 := b4 0x0 0x1000008000000000 0x4000000000 0x0
def u289 := b4 0x400000000 0x0 0x0 0x200020000400000
def u290 := b4 0x7bfaffff7fff 0xefffff7fffffffff 0xffffffbfaffff7ff 0xfdf7fdbefebff7ff
def u291 := b4 0x7fffffffffff 0xfffaffff7ffffbff 0xfffcffffbfffefff 0xff7ffdfffebffdff
def u292 := b4 0x0 0x0 0x1000000000000 0x80020000400000
def u293 := b4 0x0 0x5000080000400 0x2000000001000 0x1000200
def u294 := b4 0x8000 0x0 0x40000000 0x0
def u295 := b4 0x0 0x1000 0x0 0x20000400000
def u296 := b4 0x7ffbffef7fff 0xffffffefffffafff 0xf7ff7fbfafffefff 0xfdfffcfffeb7ffff
def u297 := b4 0x400100000 0x4000 0x10000000 0x0
def u298 := b4 0x0 0x1000000000 0x800004000001000 0x0
def u299 := b4 0x0 0x0 0x2000010000000 0x0
def u300 := b4 0x100000000 0x0 0x800 0x0
def u301 := b4 0x0 0x1000000000 0x0 0x24000000000
def u302 := b4 0x0 0xa000000000800000 0x2000000042000010 0x0
def u303 := b4 0x7ffeffffffff 0x5fffffefff7fffff 0xdffd7fffadfff7ef 0xfffffdbfffffffff
def u304 := b4 0x0 0x1000000000 0x2800050000800 0x20001000000
def u305 := b4 0x7fffffffffff 0xffffffefffffffff 0xfffd7fffaffff7ff 0xfffffdfffeffffff
def u306 := b4 0x10000000 0x0 0x0 0x20000000000
def u307 := b4 0x200 0x0 0x0 0x1000000
def u308 := b4 0x0 0x400000 0x0 0x4000000000
def u309 := b4 0x400000000 0x8 0x0 0x0
def u310 := b4 0x7ffbefff7dff 0xffffffefffbffff7 0xfffd7fffafeff7ff 0xfdfefdbff6bfffff
def u311 := b4 0x8000 0x0 0x2000000000000 0x0
def u312 := b4 0x100000000 0x0 0x2000000000000 0x10000
def u313 := b4 0x400020000 0x1000000000004000 0x140 0x100000000
def u314 := b4 0x7ffafffd7fff 0xefffffffffffbfff 0xfffd7fffeffffebf 0xfdfffdbefffeffff
def u315 := b4 0x100000 0x0 0x0 0x1000000
def u316 := b4 0x0 0x4000 0x0 0x4000000000
def u317 := b4 0x7ffaffef7fff 0xffffffefffffbfff 0xfffd7fbfbfbfe7ff 0xfdfffcbffeb7ffff
def u318 := b4 0x0 0x0 0x800 0x20000000000
def u319 := b4 0x400000000 0x0 0x2000000000000 0x0
def u320 := b4 0x0 0x4000000000000 0x0 0x200000000000000
def u321 := b4 0x2000000000 0x1000000000 0x0 0x0
def u322 := b4 0x400000000 0x400 0x800000000000 0x0
def u323 := b4 0x7fdaffffffff 0xfffbffeffffffbff 0xfffd7fffafffffff 0xfd7ffdbffffffdff
def u324 := b4 0x0 0x0 0x2000000000000 0x80020000000200
def u325 := b4 0x7ffaffff7fff 0xffffffefffffffff 0xfffd7fffaffff7ff 0xfdfffdbffebfffff
def u326 := b4 0x400008000 0x0 0x2000050000800 0x20001400000
def u327 := b4 0x0 0x0 0x10000000 0x4000000000
def u328 := b4 0x100000000 0x0 0x800000000000 0x20000000000
def u329 := b4 0x7ffeffff7fff 0xffffffefffffffff 0xffff7fffaffff7ff 0xfdbffdbdffbdff7f
def u330 := b4 0x8000 0x1000000000 0x40000800 0x200000000400000
def u331 := b4 0x1000 0x0 0x800000000000 0x0
def u332 := b4 0x0 0x0 0x50000000 0x0
def u333 := b4 0x0 0x1000000000 0x0 0x20000400000
def u334 := b4 0x0 0x80000000000200 0x40000000000002 0x1000008000000
def u335 := b4 0x7fffffffefff 0xff7fffeffffffdff 0xffbf7fffaffffffd 0xfffefdfff7bfffff
def u336 := b4 0x0 0x1000200000 0x0 0x0
def u337 := b4 0x400000000 0x0 0x40000000 0x0
def u338 := b4 0x8400 0x800000 0x0 0x0
def u339 := b4 0x0 0x0 0x80200000 0x2000000000000
def u340 := b4 0x7ffaffff7bff 0x7fdfffefff5dffff 0xeffd7fff2fdfb7ff 0xfdfdffbffebfffbf
def u341 := b4 0x0 0x8020000000020000 0x1000000000000000 0x0
def u342 := b4 0x0 0x0 0x2000000004800 0x1000040
def u343 := b4 0x80001 0x2800 0x400002000000000 0x0
def u344 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffdfffffffff 0xffffffffffffffff
def u345 := b4 0x0 0x0 0x800000000000 0x4000000000
def u346 := b4 0x100000000 0x0 0x10000000 0x20000000000
def u347 := b4 0x400800000 0x1000000000 0x40000000 0x200000000000000
def u348 := b4 0x7ffaff7fffff 0xffffffefffffffff 0xffff7fffafffffff 0xfdfffdbfffffffff
def u349 := b4 0x0 0x0 0x2000000000000 0x200000000000000
def u350 := b4 0x400000000 0x1000000000 0x0 0x0
def u351 := b4 0x80000000000 0x0 0x800010000000 0x0
def u352 := b4 0x100000000 0x0 0x40000000 0x1000000
def u353 := b4 0x0 0x2000010001 0x0 0x0
def u354 := b4 0x0 0x0 0x40000000040000 0x2000000000000000
def u355 := b4 0x77faffffffff 0xffffffcffffefffe 0xffbd7fffaffbffff 0xddffffbffebfffff
def u356 := b4 0x7ffabfff7fff 0xffffffefdfffffff 0xfffd7affbf7ff7fb 0xfdfffcbffebfffef
def u357 := b4 0x0 0x1000000000 0x800 0x0
def u358 := b4 0x0 0x0 0x800000000000 0x20000400000
def u359 := b4 0x400008000 0x0 0x2000000000000 0x200004001000000
def u360 := b4 0x81001 0x2800 0x400002000200000 0x0
def u361 := b4 0x7ffffff7effe 0xffffffffffffd7ff 0xfbffffdfffdfffff 0xffffffffffffffff
def u362 := b4 0x0 0x0 0x800000000000 0x200000000000000
def u363 := b4 0x14 0x2000000000000 0x0 0x0
def u364 := b4 0x0 0x10001004 0x0 0x0
def u365 := b4 0x400008000 0x0 0x200 0x4000000000
def u366 := b4 0x7ffaffff7feb 0xfffdffffefffeffb 0xffff7fffaffffdff 0xfdfffdbffebfffff
def u367 := b4 0x400000000 0x0 0x8040000000 0x8000000000000000
def u368 := b4 0x8000000 0x4000000 0x100000 0x20001400000
def u369 := b4 0x7ffaf7ff7fff 0xfffffffffbffffff 0xffff7f7fafeff7ff 0x7ffffdbffebfffff
def u370 := b4 0x100000000 0x0 0x0 0x200000000000000
def u371 := b4 0x0 0x0 0x2000010000800 0x0
def u372 := b4 0x7ffaffffffff 0xefffff6fffffffff 0xfffd7fbfaffff7ff 0xfdf7ffbefebff7ff
def u373 := b4 0x400000000 0x1000000000 0x0 0x1400000
def u374 := b4 0x80001 0x202800 0x400002000200800 0x8000000000
def u375 := b4 0x7ffffff7fffe 0xffffffffffdfd7ff 0xfbffffdfffdff7ff 0xffffff7fffffffff
def u376 := b4 0x0 0x5000000000400 0x0 0x4000000000
def u377 := b4 0x0 0x80000000 0x3000000000000 0x1400000
def u378 := b4 0x7fffffffffff 0xfffaffff7ffffbff 0xfffc7fffbfffffff 0xfffffdbffebfffff
def u379 := b4 0x0 0x1000000000 0x40000000 0x20000000000
def u380 := b4 0x8000 0x0 0x2000000000800 0x0
def u381 := b4 0x100000 0x5000 0x0 0x200000000000000
def u382 := b4 0x400000000 0x0 0x800004000001000 0x1000000
def u383 := b4 0x7ffbffef7fff 0xffffffefffffafff 0xf7fd7fbfbfffe7ff 0xfdfffdbffebfffff
def u384 := b4 0x0 0x0 0x800002000000 0x0
def u385 := b4 0x100000000 0x0 0x2000000010000000 0x0
def u386 := b4 0x0 0x1000000000 0x800 0x4000000000
def u387 := b4 0x0 0xa000000000800000 0x2000040000000 0x20000000000
def u388 := b4 0x7ffeffffffff 0x5fffffefff7fffff 0xdffd7fffadfff7ff 0xfffffdbfffffffff
def u389 := b4 0x100000000 0x1000000000 0x2000040000000 0x0
def u390 := b4 0x7ffeffffffff 0xffffffefffffffff 0xfffdffffbfffffff 0xffffffffffffffff
def u391 := b4 0x10008000 0x0 0x0 0x0
def u392 := b4 0x200 0x0 0x800 0x0
def u393 := b4 0x0 0x400000 0x2000000000000 0x0
def u394 := b4 0x100000000 0x8 0x0 0x0
def u395 := b4 0x0 0x0 0x400000000000 0x20000000000
def u396 := b4 0x0 0x0 0x100000 0x1000000
def u397 := b4 0x7ffeefff7dff 0xffffffefffbffff7 0xfffd3fffafeff7ff 0xfdfefdbffebfffff
def u398 := b4 0x100000000 0x0 0x10000100 0x0
def u399 := b4 0x8000 0x0 0x0 0x200004000000000
def u400 := b4 0x400020000 0x1000000000004000 0x2000000000000 0x20000000000
def u401 := b4 0x7ffafffd7fff 0xefffffffffffbfff 0xfffd7fffeffffeff 0xfdfffdbfffffffff
def u402 := b4 0x500008000 0x0 0x2000050000000 0x200000001000000
def u403 := b4 0x7ffaffff7fff 0xffffffffffffffff 0xfffdffffafffffff 0xfdfffffffeffffff
def u404 := b4 0x7ffaffef7fff 0xffffffefffffbfff 0xf7fd7fbfafbfe7ff 0xfdfffcbffef7ffff
def u405 := b4 0x100000 0x0 0x800 0x0
def u406 := b4 0x8000 0x4000 0x0 0x0
def u407 := b4 0x400000000 0x0 0x800000000000000 0x0
def u408 := b4 0x0 0x0 0x2004000000000 0x0
def u409 := b4 0x0 0x0 0x10400000 0x0
def u410 := b4 0x0 0x0 0x1000 0x20000000000
def u411 := b4 0x100000000 0x0 0x2000000000000 0x0
def u412 := b4 0x2000000000 0x0 0x10000000 0x0
def u413 := b4 0x0 0x4000000000400 0x401000000000000 0x0
def u414 := b4 0x400000000 0x0 0x1000 0x80000000000200
def u415 := b4 0x7fdaffffffff 0xfffbffeffffffbff 0xfbfc7fffafffefff 0xfd7fffbffffffdff
def u416 := b4 0x400008000 0x0 0x2000040000800 0x200020001400000
def u417 := b4 0x1 0x800 0x0 0x0
def u418 := b4 0x80000 0x2000 0x200000 0x0
def u419 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xffffffffffdfffff 0xffffffffffffffff
def u420 := b4 0x40000 0x0 0x800000000000 0x24000000000
def u421 := b4 0x7ffefffb7fff 0xffffffefffffffff 0xffff7fffafffffff 0xfdbffdbdffbdff7f
def u422 := b4 0x0 0x0 0x40000000 0x240000200020000
def u423 := b4 0x100008000 0x1000000000 0x10000000 0x400080
def u424 := b4 0x0 0x0 0x800040000000 0x20000000000
def u425 := b4 0x7ffeffff7fff 0xffffffefffffffff 0xffbf7fffbffff7fd 0xfdfefdbff6bffffd
def u426 := b4 0x0 0x0 0x40000000000002 0x1004008000000
def u427 := b4 0x100008000 0x1000000000 0x800 0x200000001400002
def u428 := b4 0x100000400 0x0 0x0 0x0
def u429 := b4 0x0 0x0 0x10000000 0x400000
def u430 := b4 0x8000 0x0 0x0 0x24000000000
def u431 := b4 0x400000000 0xa00000 0x0 0x0
def u432 := b4 0x1000000000 0x0 0x80200000 0x0
def u433 := b4 0x0 0x8000000000000000 0x0 0x2000010000000
def u434 := b4 0x0 0x20000000020000 0x1002000000000800 0x0
def u435 := b4 0x7feaffff7bff 0x7fdfffefff5dffff 0xeffd7fff6fdff7ff 0xfdfdfdbfefbfffff
def u436 := b4 0x7fffffffffff 0xffffffffffffffff 0xffffffdfffdff7ff 0xffffff7ffffbfbff
def u437 := b4 0x0 0x0 0x2000200800 0x8000040400
def u438 := b4 0x0 0x0 0x800000000000 0x24000000000
def u439 := b4 0x100800004 0x100000 0x10000000 0x200000000000000
def u440 := b4 0x0 0x1000000002 0x40001000 0x401000
def u441 := b4 0x7ffeff7ffffb 0xffffffefffeffffd 0xffff7fffafffefff 0xfdfffdbfffbfefff
def u442 := b4 0x80000000000 0x0 0x0 0x200004000000000
def u443 := b4 0x400000000 0x0 0x2000000000000 0x8000
def u444 := b4 0x100000000 0x1000000000 0x800010000000 0x1000000
def u445 := b4 0x77faffffffff 0xffffffcffffefffe 0xffbd7fffeffbffff 0xddffffbffeff7fff
def u446 := b4 0x80001 0x2800 0x400002000200800 0x88000000000
def u447 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffdfffdff7ff 0xfffff77fffffffff
def u448 := b4 0x28000000000 0x0 0x50000800 0x200020001400000
def u449 := b4 0x7d7fffffffff 0xffffffffffffffff 0xffffffffaffff7ff 0xfdfffdfffebfffff
def u450 := b4 0x100000000 0x0 0x800 0x400000
def u451 := b4 0x0 0x1000000000 0x40000000 0x0
def u452 := b4 0x40000000 0x20000000 0x800000000000 0x0
def u453 := b4 0x0 0x0 0x50000000000 0x1000000
def u454 := b4 0x0 0x0 0x800004 0x4000000000
def u455 := b4 0x0 0x0 0x2000000000000 0x10000000010
def u456 := b4 0x400000000 0x0 0x10000000 0x200020000000000
def u457 := b4 0x7ffabfffffff 0xffffffefdfffffff 0xfffd7affaf7ff7fb 0xfdfffcbffebfffef
def u458 := b4 0x81001 0x2800 0x400002000000000 0x0
def u459 := b4 0x7ffffff7effe 0xffffffffffffd7ff 0xfbffffdfffffffff 0xffffffffffffffff
def u460 := b4 0x8500048000 0x1000000000 0x0 0x20001400000
def u461 := b4 0x7f7afffb7fff 0xffffffefffffffff 0xffffffffffffffff 0xfffffdfffebfffff
def u462 := b4 0x0 0x0 0x40000000 0x4000000000
def u463 := b4 0x10 0x0 0x10000000 0x0
def u464 := b4 0x400000004 0x2000000000000 0x0 0x0
def u465 := b4 0x0 0x10001000 0x800000000800 0x0
def u466 := b4 0x0 0x4 0x2000000000200 0x1000000
def u467 := b4 0x7ffaffffffeb 0xfffdffffefffeffb 0xfffd7fffaffff5ff 0xfdffffbffeffffff
def u468 := b4 0x80001 0x2800 0x400002000200800 0x80000000000000
def u469 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffdfffdff7ff 0xff7fffffffffffff
def u470 := b4 0x8000 0x0 0x0 0x4000000000
def u471 := b4 0x408000000 0x4000000 0x800 0x0
def u472 := b4 0x0 0x0 0x8000100000 0x8000800000000000
def u473 := b4 0x0 0x0 0x50000000 0x2000000002
def u474 := b4 0x7ffbf7ff7fff 0xfffffffffbffffff 0xffff7f7fafeff7ff 0x7fff7f9ffffffffd
def u475 := b4 0x100000000 0x0 0x10000000 0x400000
def u476 := b4 0x40000000000 0x0 0x40000000 0x0
def u477 := b4 0x0 0x1000008000000000 0x800 0x0
def u478 := b4 0x400000000 0x0 0x4000000000 0x8000000000000
def u479 := b4 0x7bfaffff7fff 0xefffff7fffffffff 0xffff7fbfaffff7ff 0xfdf7fdbefebff7ff
def u480 := b4 0x80001 0x202800 0x400002000200800 0x0
def u481 := b4 0x7ffffff7fffe 0xffffffffffdfd7ff 0xfbffffdfffdff7ff 0xffffffffffffffff
def u482 := b4 0x0 0x5000000000000 0x40000000 0x20000000000
def u483 := b4 0x0 0x80000400 0x1000000001000 0x80000000000000
def u484 := b4 0x7fffffffffff 0xfffaffff7ffffbff 0xfffe7fffbfffefff 0xff7ffdbfffbfffff
def u485 := b4 0x100000 0x0 0x800000000000 0x0
def u486 := b4 0x0 0x5000 0x800000000000000 0x0
def u487 := b4 0x0 0x0 0x4000001000 0x10000000000
def u488 := b4 0x7ffeffefffff 0xffffffefffffafff 0xf7fd7fbfefffefff 0xfdfffcbffebfffff
def u489 := b4 0x100000000 0x1000000000 0x2000010000000 0x200020001400000
def u490 := b4 0x100000000 0x0 0x800010000000 0x0
def u491 := b4 0x0 0xa000001000800000 0x2000000000000000 0x0
def u492 := b4 0x0 0x0 0x2000010 0x4000400008
def u493 := b4 0x7ffeffffffff 0x5fffffefff7fffff 0xdfff7fffedffffef 0xffffffbfffbffff7
def u494 := b4 0x100000000 0x1000000000 0x2000 0x0
def u495 := b4 0x20000000000 0x800010000000000 0x22000450000000 0x8000001000000
def u496 := b4 0x7dfeffffffff 0xf7fffeefffffffff 0xffddfffbafffdfff 0xfff7fffffeffffff
def u497 := b4 0x7ffaefff7dff 0xffffffefffbffff7 0xfffd3fffafeff7ff 0xfffefdbff6bfffff
def u498 := b4 0x100000000 0x0 0x0 0x1000000
def u499 := b4 0x10000000 0x0 0x0 0x400000
def u500 := b4 0x200 0x1000000000 0x0 0x0
def u501 := b4 0x0 0x400000 0x800000000000 0x0
def u502 := b4 0x0 0x8 0x40000000 0x0
def u503 := b4 0x8000 0x0 0x400000000000 0x0
def u504 := b4 0x0 0x0 0x100800 0x0
def u505 := b4 0x400000000 0x0 0x2000000000000 0x1000000000000
def u506 := b4 0x20000 0x1000000000004000 0x140 0x0
def u507 := b4 0x7ffefffdffff 0xefffffffffffbfff 0xffff7fffeffffebf 0xfdffffbefffeffbf
def u508 := b4 0x0 0x0 0x50000000 0x200000000000000
def u509 := b4 0x7fffffffffff 0xffffffffffffffff 0xffffffffafffffff 0xfdffffffffffffff
def u510 := b4 0x0 0x0 0x10000000 0x1000000
def u511 := b4 0x0 0x1000000000 0x0 0x20000000000
def u512 := b4 0x100000 0x0 0x0 0x400000
def u513 := b4 0x0 0x4000 0x800000000000 0x0
def u514 := b4 0x0 0x0 0x800000000000000 0x200000000000000
def u515 := b4 0x0 0x0 0x4040000000 0x0
def u516 := b4 0x0 0x0 0x400800 0x0
def u517 := b4 0x8000 0x0 0x1000 0x0
def u518 := b4 0x7ffeffef7fff 0xffffffefffffbfff 0xf7fd7fbfafbfe7ff 0xfdfffdbffeb7ffff
def u519 := b4 0x0 0x0 0x2000000000000 0x4000080000
def u520 := b4 0x2000000000 0x4000000000400 0x0 0x0
def u521 := b4 0x0 0x0 0x401000000001000 0x0
def u522 := b4 0x0 0x1000000000 0x0 0x80000000000200
def u523 := b4 0x7fdeffffffff 0xfffbffeffffffbff 0xfbfeffffafffefff 0xff7fffbffffffdff
def u524 := b4 0x400008000 0x0 0x2000040000800 0x20001400000
def u525 := b4 0x80001 0x2800 0x400002000200000 0x0
def u526 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffdfffdfffff 0xffffffffffffffff
def u527 := b4 0x80001 0x2800 0x0 0x0
def u528 := b4 0x0 0x0 0x400002000200800 0x0
def u529 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffdfffdff7ff 0xffffffffffffffff
def u530 := b4 0x400 0xa00000 0x800080200000 0x0
def u531 := b4 0x1000008000 0x8020000000020000 0x1000000000004000 0x2000010000000
def u532 := b4 0x7fefffff7bff 0x7fdfffffff5dffff 0xefff7fff7fdfbfff 0xfffdffffefffffff
def u533 := b4 0x80000000000 0x2000010001 0x40000000040000 0x2000000000000000
def u534 := b4 0x77ffffffffff 0xffffffdffffefffe 0xffbffffffffbffff 0xdfffffffffffffff
def u535 := b4 0x40000000 0x20000000 0x50000800004 0x0
def u536 := b4 0x7fffbfffffff 0xffffffffdfffffff 0xfffffaffff7ffffb 0xffffffffffffffff
def u537 := b4 0x14 0x2000010000000 0x40000000 0x0
def u538 := b4 0x7fffffffffeb 0xfffdffffefffffff 0xffffffffbfffffff 0xffffffffffffffff
def u539 := b4 0x8000000 0x4000000 0x808000100000 0x8000800000000000
def u540 := b4 0x7ffff7ffffff 0xfffffffffbffffff 0xffff7f7fffefffff 0x7fff7fffffffffff
def u541 := b4 0x40100000000 0x1000008000000000 0x800000000000 0x0
def u542 := b4 0x7bfeffffffff 0xefffff7fffffffff 0xffff7fffffffffff 0xffffffffffffffff
def u543 := b4 0x100000 0x5000 0x800004000001000 0x4000000000
def u544 := b4 0x7fffffefffff 0xffffffffffffafff 0xf7ffffbfffffefff 0xffffffbfffffffff
def u545 := b4 0x10008200 0x400008 0x400000000000 0x0
def u546 := b4 0x7fffefff7dff 0xffffffffffbffff7 0xffffbfffffffffff 0xffffffffffffffff
def u547 := b4 0x100000 0x4000 0x800004000400800 0x0
def u548 := b4 0x7fffffefffff 0xffffffffffffbfff 0xf7ffffbfffbff7ff 0xffffffffffffffff
def u549 := b4 0x2000000000 0x4000000000400 0x401000000001000 0x80000000000000
def u550 := b4 0x7fdfffffffff 0xfffbfffffffffbff 0xfbfeffffffffefff 0xff7fffffffffffff
def u551 := b4 0x7ffaffff7fff 0xffffffefffffffff 0xfffd7fffaffff7ff 0xfdfffdbfffbfffff
def u552 := b4 0x0 0x1000000000 0x10000000 0x0
def u553 := b4 0x0 0x0 0x40000000 0x200020000400000
def u554 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffffffdfffff 0xffffffffffffffff
def u555 := b4 0x80001 0x2000 0x0 0x0
def u556 := b4 0x0 0x800 0x400002000000000 0x0
def u557 := b4 0x0 0x0 0x200800 0x8000000000
def u558 := b4 0x7ffffff7fffe 0xffffffffffffd7ff 0xfbffffdfffdff7ff 0xffffff7fffffffff
def u559 := b4 0x7fffffffffff 0xffffffffffffffff 0xffffffdfffdff7ff 0xffffff7ffffbffff
def u560 := b4 0x0 0x0 0x2000200800 0x8000040000
def u561 := b4 0x7ffffffffffe 0xffffffffffffd7ff 0xfbffffdfffdff7ff 0xffffff7ffffbffff
def u562 := b4 0x7fffffffffff 0xffffffffffffd7ff 0xfbffffdfffdff7ff 0xffffff7ffffbffff
def u563 := b4 0x0 0x2800 0x0 0x0
def u564 := b4 0x0 0x0 0x400002000000000 0x0
def u565 := b4 0x0 0x0 0x200800 0x0
def u566 := b4 0x7ffffff7ffff 0xffffffffffffd7ff 0xfbffffffffdfffff 0xffffffffffffffff
def u567 := b4 0x0 0x2000 0x400000000000000 0x0
def u568 := b4 0x80001 0x2800 0x400002000200800 0x8000000000
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma ffull2 : mFull2 [shFull] = true := by decide +kernel
lemma imp_ts2 {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : Q.all (fun x => Nat.ble L (x.2 + 16)) = true) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 E Q Z (L - 1) t p = false) : Imp E Z L :=
  imp_of2 hE hp (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 hL x hx)) hI h
lemma one2 {E Q : List (ℕ × ℕ)} {Z K t : ℕ} (h : chk2 E Q Z K t shFull = false) : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 E Q Z K t p = false :=
  ⟨[shFull], ffull2, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
noncomputable def okT2 (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk2 E Q Z (L - 1) t shFull)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_0 : rt3_0.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_1 : rt3_1.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_2 : rt3_2.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_3 : rt3_3.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_4 : rt3_4.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_5 : rt3_5.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_6 : rt3_6.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3_7 : rt3_7.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
abbrev Cj0 (t : ℕ) (s : Sh) := chk2 [] q0 7 11 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_p : pOk 7 q0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_q : q0.all (fun x => Nat.ble 12 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_0 : Cj0 0 (sF (k1 162) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_1 : Cj0 0 (sF (k1 133) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_2 : Cj0 0 (sF (k1 215) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_3 : Cj0 0 (sF (k1 212) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_4 : Cj0 0 (sF (k1 189) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_5 : Cj0 0 (sF (k1 28) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_6 : Cj0 0 (sF (k1 207) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_7 : Cj0 0 (sF (k1 152) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_8 : Cj0 0 (sF (k1 77) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_9 : Cj0 0 (sF (k1 73) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_10 : Cj0 0 (sF (k1 24) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_11 : Cj0 0 (sF u0 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_12 : Cj0 0 ⟨u1, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_13 : Cj0 0 (sF (k1 102) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_14 : Cj0 0 (sF (k1 234) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_15 : Cj0 0 (sF (k1 50) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_16 : Cj0 0 (sF (k1 155) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_17 : Cj0 0 (sF (k1 18) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_18 : Cj0 0 (sF (k1 74) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_19 : Cj0 0 (sF (k1 129) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_20 : Cj0 0 (sF (k1 102) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_21 : Cj0 0 (sF (k1 234) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_22 : Cj0 0 (sF (k1 50) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_23 : Cj0 0 (sF (k1 18) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_24 : Cj0 0 (sF (k1 129) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_25 : Cj0 0 (sF (k1 155) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_0_26 : Cj0 0 (sF (k1 74) 1) := by decide +kernel
def Lj0_0 : List Sh := [(sF (k1 162) 2), (sF (k1 133) 2), (sF (k1 215) 2), (sF (k1 212) 2), (sF (k1 189) 2), (sF (k1 28) 2), (sF (k1 207) 2), (sF (k1 152) 2), (sF (k1 77) 2), (sF (k1 73) 2), (sF (k1 24) 2), (sF u0 2), ⟨u1, 2, FF, FF, FF, FF, 1⟩, (sF (k1 102) 0), (sF (k1 234) 0), (sF (k1 50) 0), (sF (k1 155) 0), (sF (k1 18) 0), (sF (k1 74) 0), (sF (k1 129) 0), (sF (k1 102) 1), (sF (k1 234) 1), (sF (k1 50) 1), (sF (k1 18) 1), (sF (k1 129) 1), (sF (k1 155) 1), (sF (k1 74) 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_f_0 : mFull2 Lj0_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j0_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 7 11 0 p = false := by
  refine ⟨Lj0_0, j0_f_0, fun p hp => ?_⟩
  simp only [Lj0_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j0_0_0, j0_0_1, j0_0_2, j0_0_3, j0_0_4, j0_0_5, j0_0_6, j0_0_7, j0_0_8, j0_0_9, j0_0_10, j0_0_11, j0_0_12, j0_0_13, j0_0_14, j0_0_15, j0_0_16, j0_0_17, j0_0_18, j0_0_19, j0_0_20, j0_0_21, j0_0_22, j0_0_23, j0_0_24, j0_0_25, j0_0_26]
set_option maxHeartbeats 0 in lemma j0_1_0 : Cj0 1 (sF u2 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_1_1 : Cj0 1 (sF u3 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_1_2 : Cj0 1 (sF u4 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_1_3 : Cj0 1 (sF u5 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_1_4 : Cj0 1 (sF u6 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_1_5 : Cj0 1 (sN FF FF 1) := by decide +kernel
def Lj0_1 : List Sh := [(sF u2 2), (sF u3 2), (sF u4 2), (sF u5 2), (sF u6 2), (sN FF FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_f_1 : mFull2 Lj0_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j0_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 7 11 1 p = false := by
  refine ⟨Lj0_1, j0_f_1, fun p hp => ?_⟩
  simp only [Lj0_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j0_1_0, j0_1_1, j0_1_2, j0_1_3, j0_1_4, j0_1_5]
set_option maxHeartbeats 0 in lemma j0_2_0 : Cj0 2 (sF u7 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_2_1 : Cj0 2 (sF u8 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j0_2_2 : Cj0 2 (sN FF FF 1) := by decide +kernel
def Lj0_2 : List Sh := [(sF u7 2), (sF u8 2), (sN FF FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_f_2 : mFull2 Lj0_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j0_e_2 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 7 11 2 p = false := by
  refine ⟨Lj0_2, j0_f_2, fun p hp => ?_⟩
  simp only [Lj0_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [j0_2_0, j0_2_1, j0_2_2]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_hi_0 : okT2 [] q0 7 12 [3, 4, 5] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_hi_1 : okT2 [] q0 7 12 [6, 7, 8] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j0_hi_2 : okT2 [] q0 7 12 [9, 10, 11] = true := by decide +kernel
lemma i_j0 : Imp [] 7 12 := imp_ts2 (Or.inl rfl) j0_p j0_q (by simp [q0]) (fun t ht => by
  have hh_0 := j0_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h3, h4, h5⟩ := hh_0
  have hh_1 := j0_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h6, h7, h8⟩ := hh_1
  have hh_2 := j0_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h9, h10, h11⟩ := hh_2
  interval_cases t
  · exact j0_e_0
  · exact j0_e_1
  · exact j0_e_2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
)
abbrev Cj1 (t : ℕ) (s : Sh) := chk2 [] q0 11 10 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j1_p : pOk 11 q0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j1_q : q0.all (fun x => Nat.ble 11 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j1_0_0 : Cj1 0 (sF u9 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j1_0_1 : Cj1 0 ⟨u10, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj1_0 : List Sh := [(sF u9 2), ⟨u10, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j1_f_0 : mFull2 Lj1_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j1_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 11 10 0 p = false := by
  refine ⟨Lj1_0, j1_f_0, fun p hp => ?_⟩
  simp only [Lj1_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j1_0_0, j1_0_1]
set_option maxHeartbeats 0 in lemma j1_1 : Cj1 1 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j1_hi_0 : okT2 [] q0 11 11 [2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j1_hi_1 : okT2 [] q0 11 11 [5, 6, 7] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j1_hi_2 : okT2 [] q0 11 11 [8, 9, 10] = true := by decide +kernel
lemma i_j1 : Imp [] 11 11 := imp_ts2 (Or.inl rfl) j1_p j1_q (by simp [q0]) (fun t ht => by
  have hh_0 := j1_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h2, h3, h4⟩ := hh_0
  have hh_1 := j1_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h5, h6, h7⟩ := hh_1
  have hh_2 := j1_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h8, h9, h10⟩ := hh_2
  interval_cases t
  · exact j1_e_0
  · exact one2 j1_1
  · exact one2 h2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
)
abbrev Cj2 (t : ℕ) (s : Sh) := chk2 [] q0 13 10 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j2_p : pOk 13 q0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j2_q : q0.all (fun x => Nat.ble 11 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j2_0_0 : Cj2 0 (sF u11 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j2_0_1 : Cj2 0 ⟨u12, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj2_0 : List Sh := [(sF u11 2), ⟨u12, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j2_f_0 : mFull2 Lj2_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j2_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 13 10 0 p = false := by
  refine ⟨Lj2_0, j2_f_0, fun p hp => ?_⟩
  simp only [Lj2_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j2_0_0, j2_0_1]
set_option maxHeartbeats 0 in lemma j2_1 : Cj2 1 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j2_hi_0 : okT2 [] q0 13 11 [2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j2_hi_1 : okT2 [] q0 13 11 [5, 6, 7] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j2_hi_2 : okT2 [] q0 13 11 [8, 9, 10] = true := by decide +kernel
lemma i_j2 : Imp [] 13 11 := imp_ts2 (Or.inl rfl) j2_p j2_q (by simp [q0]) (fun t ht => by
  have hh_0 := j2_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h2, h3, h4⟩ := hh_0
  have hh_1 := j2_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h5, h6, h7⟩ := hh_1
  have hh_2 := j2_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h8, h9, h10⟩ := hh_2
  interval_cases t
  · exact j2_e_0
  · exact one2 j2_1
  · exact one2 h2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
)
abbrev Cj3 (t : ℕ) (s : Sh) := chk2 [] q0 19 10 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j3_p : pOk 19 q0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j3_q : q0.all (fun x => Nat.ble 11 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j3_0_0 : Cj3 0 (sF u13 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j3_0_1 : Cj3 0 ⟨u14, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj3_0 : List Sh := [(sF u13 2), ⟨u14, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j3_f_0 : mFull2 Lj3_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j3_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 19 10 0 p = false := by
  refine ⟨Lj3_0, j3_f_0, fun p hp => ?_⟩
  simp only [Lj3_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j3_0_0, j3_0_1]
set_option maxHeartbeats 0 in lemma j3_1 : Cj3 1 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j3_hi_0 : okT2 [] q0 19 11 [2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j3_hi_1 : okT2 [] q0 19 11 [5, 6, 7] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j3_hi_2 : okT2 [] q0 19 11 [8, 9, 10] = true := by decide +kernel
lemma i_j3 : Imp [] 19 11 := imp_ts2 (Or.inl rfl) j3_p j3_q (by simp [q0]) (fun t ht => by
  have hh_0 := j3_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h2, h3, h4⟩ := hh_0
  have hh_1 := j3_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h5, h6, h7⟩ := hh_1
  have hh_2 := j3_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h8, h9, h10⟩ := hh_2
  interval_cases t
  · exact j3_e_0
  · exact one2 j3_1
  · exact one2 h2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
)
abbrev Cj4 (t : ℕ) (s : Sh) := chk2 [] q0 21 10 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j4_p : pOk 21 q0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j4_q : q0.all (fun x => Nat.ble 11 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j4_0_0 : Cj4 0 (sF u15 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j4_0_1 : Cj4 0 ⟨u16, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj4_0 : List Sh := [(sF u15 2), ⟨u16, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j4_f_0 : mFull2 Lj4_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j4_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q0 21 10 0 p = false := by
  refine ⟨Lj4_0, j4_f_0, fun p hp => ?_⟩
  simp only [Lj4_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j4_0_0, j4_0_1]
set_option maxHeartbeats 0 in lemma j4_1 : Cj4 1 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j4_hi_0 : okT2 [] q0 21 11 [2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j4_hi_1 : okT2 [] q0 21 11 [5, 6, 7] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j4_hi_2 : okT2 [] q0 21 11 [8, 9, 10] = true := by decide +kernel
lemma i_j4 : Imp [] 21 11 := imp_ts2 (Or.inl rfl) j4_p j4_q (by simp [q0]) (fun t ht => by
  have hh_0 := j4_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h2, h3, h4⟩ := hh_0
  have hh_1 := j4_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h5, h6, h7⟩ := hh_1
  have hh_2 := j4_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h8, h9, h10⟩ := hh_2
  interval_cases t
  · exact j4_e_0
  · exact one2 j4_1
  · exact one2 h2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
)
lemma i3 : ∀ e ∈ rt3, Imp [] e.1 e.2 := apI (okAll (T := []) r3_0 (by simp)) (apI (okAll (T := []) r3_1 (by simp)) (apI (okAll (T := []) r3_2 (by simp)) (apI (okAll (T := []) r3_3 (by simp)) (apI (okAll (T := []) r3_4 (by simp)) (apI (okAll (T := []) r3_5 (by simp)) (apI (okAll (T := []) r3_6 (by simp)) (apI (okAll (T := []) r3_7 (by simp)) (apI (singI i_j0) (apI (singI i_j1) (apI (singI i_j2) (apI (singI i_j3) (singI i_j4))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2_0 : rt2_0.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2_1 : rt2_1.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
def q2_10 : List (ℕ × ℕ) := rt3.filter (fun e => [11, 14, 26, 42, 74, 138, 266, 522].contains e.1)
lemma iq2_10 : ∀ e ∈ q2_10, Imp [] e.1 e.2 := fun e he => i3 e (List.mem_of_mem_filter he)
abbrev Cj5 (t : ℕ) (s : Sh) := chk2 [] q2_10 10 12 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_p : pOk 10 q2_10 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_q : q2_10.all (fun x => Nat.ble 13 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j5_0_0 : Cj5 0 (sF u17 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j5_0_1 : Cj5 0 (sF u18 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j5_0_2 : Cj5 0 ⟨u19, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj5_0 : List Sh := [(sF u17 2), (sF u18 2), ⟨u19, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_f_0 : mFull2 Lj5_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j5_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q2_10 10 12 0 p = false := by
  refine ⟨Lj5_0, j5_f_0, fun p hp => ?_⟩
  simp only [Lj5_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [j5_0_0, j5_0_1, j5_0_2]
set_option maxHeartbeats 0 in lemma j5_1_0 : Cj5 1 (sF u20 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j5_1_1 : Cj5 1 ⟨u21, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj5_1 : List Sh := [(sF u20 2), ⟨u21, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_f_1 : mFull2 Lj5_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j5_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q2_10 10 12 1 p = false := by
  refine ⟨Lj5_1, j5_f_1, fun p hp => ?_⟩
  simp only [Lj5_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j5_1_0, j5_1_1]
set_option maxHeartbeats 0 in lemma j5_2 : Cj5 2 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_hi_0 : okT2 [] q2_10 10 13 [3, 4, 5] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_hi_1 : okT2 [] q2_10 10 13 [6, 7, 8] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_hi_2 : okT2 [] q2_10 10 13 [9, 10, 11] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j5_hi_3 : okT2 [] q2_10 10 13 [12] = true := by decide +kernel
lemma i_j5 : Imp [] 10 13 := imp_ts2 (Or.inl rfl) j5_p j5_q iq2_10 (fun t ht => by
  have hh_0 := j5_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h3, h4, h5⟩ := hh_0
  have hh_1 := j5_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h6, h7, h8⟩ := hh_1
  have hh_2 := j5_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h9, h10, h11⟩ := hh_2
  have hh_3 := j5_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  have h12 := hh_3
  interval_cases t
  · exact j5_e_0
  · exact j5_e_1
  · exact one2 j5_2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
)
def q2_12 : List (ℕ × ℕ) := rt3.filter (fun e => [13, 14, 28, 44, 140, 76, 268, 524].contains e.1)
lemma iq2_12 : ∀ e ∈ q2_12, Imp [] e.1 e.2 := fun e he => i3 e (List.mem_of_mem_filter he)
abbrev Cj6 (t : ℕ) (s : Sh) := chk2 [] q2_12 12 12 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_p : pOk 12 q2_12 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_q : q2_12.all (fun x => Nat.ble 13 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j6_0_0 : Cj6 0 (sF u22 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j6_0_1 : Cj6 0 (sF u23 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j6_0_2 : Cj6 0 ⟨u24, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj6_0 : List Sh := [(sF u22 2), (sF u23 2), ⟨u24, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_f_0 : mFull2 Lj6_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j6_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q2_12 12 12 0 p = false := by
  refine ⟨Lj6_0, j6_f_0, fun p hp => ?_⟩
  simp only [Lj6_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [j6_0_0, j6_0_1, j6_0_2]
set_option maxHeartbeats 0 in lemma j6_1_0 : Cj6 1 (sF u25 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j6_1_1 : Cj6 1 ⟨u26, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj6_1 : List Sh := [(sF u25 2), ⟨u26, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_f_1 : mFull2 Lj6_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j6_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q2_12 12 12 1 p = false := by
  refine ⟨Lj6_1, j6_f_1, fun p hp => ?_⟩
  simp only [Lj6_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j6_1_0, j6_1_1]
set_option maxHeartbeats 0 in lemma j6_2 : Cj6 2 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_hi_0 : okT2 [] q2_12 12 13 [3, 4, 5] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_hi_1 : okT2 [] q2_12 12 13 [6, 7, 8] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_hi_2 : okT2 [] q2_12 12 13 [9, 10, 11] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j6_hi_3 : okT2 [] q2_12 12 13 [12] = true := by decide +kernel
lemma i_j6 : Imp [] 12 13 := imp_ts2 (Or.inl rfl) j6_p j6_q iq2_12 (fun t ht => by
  have hh_0 := j6_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h3, h4, h5⟩ := hh_0
  have hh_1 := j6_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h6, h7, h8⟩ := hh_1
  have hh_2 := j6_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h9, h10, h11⟩ := hh_2
  have hh_3 := j6_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  have h12 := hh_3
  interval_cases t
  · exact j6_e_0
  · exact j6_e_1
  · exact one2 j6_2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
)
lemma i2 : ∀ e ∈ rt2, Imp [] e.1 e.2 := apI (okAll (T := rt3) r2_0 i3) (apI (okAll (T := rt3) r2_1 i3) (apI (singI i_j5) (singI i_j6)))
lemma i23 : ∀ e ∈ rt23, Imp [] e.1 e.2 := apI i2 i3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1_0 : rt1_0.all (fun e => okE [] (pr rt23 e.1) e) = true := by decide +kernel
def q1_2 : List (ℕ × ℕ) := rt23.filter (fun e => [3, 10, 6, 18, 66, 34, 130, 258, 514, 7, 42, 82, 138, 322, 35, 50, 131, 194, 259, 266, 530, 38, 98, 134, 146, 262, 274, 386, 515, 518, 522, 162, 290, 546, 578, 770].contains e.1)
lemma iq1_2 : ∀ e ∈ q1_2, Imp [] e.1 e.2 := fun e he => i23 e (List.mem_of_mem_filter he)
abbrev Cj7 (t : ℕ) (s : Sh) := chk2 [] q1_2 2 14 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_p : pOk 2 q1_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_q : q1_2.all (fun x => Nat.ble 15 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_0 : Cj7 0 (sB (k1 149) 1 u27 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_1 : Cj7 0 (sB (k1 149) 1 u28 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_2 : Cj7 0 (sB (k1 149) 1 u29 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_3 : Cj7 0 (sB (k1 93) 1 u30 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_4 : Cj7 0 (sB (k1 93) 1 u31 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_5 : Cj7 0 (sB (k1 140) 1 u32 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_6 : Cj7 0 (sB (k1 140) 1 u33 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_7 : Cj7 0 ⟨(k1 140), 1, u34, 0, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_8 : Cj7 0 (sB (k1 16) 1 u35 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_9 : Cj7 0 (sB (k1 16) 1 u36 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_10 : Cj7 0 (sB (k1 16) 1 u37 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_11 : Cj7 0 (sB (k1 188) 1 u38 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_12 : Cj7 0 (sB (k1 188) 1 u39 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_13 : Cj7 0 (sB (k1 235) 1 u40 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_14 : Cj7 0 (sB (k1 235) 1 u41 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_15 : Cj7 0 (sF (k1 41) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_16 : Cj7 0 (sF (k1 61) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_17 : Cj7 0 (sF (k1 233) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_18 : Cj7 0 (sF (k1 160) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_19 : Cj7 0 (sF u42 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_20 : Cj7 0 (sF u43 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_21 : Cj7 0 (sF u44 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_0_22 : Cj7 0 (sF (k1 73) 1) := by decide +kernel
def Lj7_0 : List Sh := [(sB (k1 149) 1 u27 FF), (sB (k1 149) 1 u28 0), (sB (k1 149) 1 u29 0), (sB (k1 93) 1 u30 FF), (sB (k1 93) 1 u31 0), (sB (k1 140) 1 u32 FF), (sB (k1 140) 1 u33 0), ⟨(k1 140), 1, u34, 0, FF, FF, 1⟩, (sB (k1 16) 1 u35 FF), (sB (k1 16) 1 u36 0), (sB (k1 16) 1 u37 0), (sB (k1 188) 1 u38 FF), (sB (k1 188) 1 u39 0), (sB (k1 235) 1 u40 FF), (sB (k1 235) 1 u41 0), (sF (k1 41) 2), (sF (k1 61) 2), (sF (k1 233) 2), (sF (k1 160) 2), (sF u42 2), (sF u43 0), (sF u44 0), (sF (k1 73) 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_f_0 : mFull2 Lj7_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j7_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_2 2 14 0 p = false := by
  refine ⟨Lj7_0, j7_f_0, fun p hp => ?_⟩
  simp only [Lj7_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j7_0_0, j7_0_1, j7_0_2, j7_0_3, j7_0_4, j7_0_5, j7_0_6, j7_0_7, j7_0_8, j7_0_9, j7_0_10, j7_0_11, j7_0_12, j7_0_13, j7_0_14, j7_0_15, j7_0_16, j7_0_17, j7_0_18, j7_0_19, j7_0_20, j7_0_21, j7_0_22]
set_option maxHeartbeats 0 in lemma j7_1_0 : Cj7 1 (sB (k1 149) 1 u45 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_1 : Cj7 1 (sB (k1 149) 1 u46 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_2 : Cj7 1 (sB (k1 93) 1 u47 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_3 : Cj7 1 (sB (k1 93) 1 u48 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_4 : Cj7 1 (sB (k1 140) 1 u49 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_5 : Cj7 1 (sB (k1 140) 1 u50 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_6 : Cj7 1 (sB (k1 16) 1 u51 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_7 : Cj7 1 (sB (k1 16) 1 u52 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_8 : Cj7 1 (sB (k1 188) 1 u53 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_9 : Cj7 1 ⟨(k1 188), 1, u54, 0, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_10 : Cj7 1 (sF u55 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_11 : Cj7 1 (sF u56 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_12 : Cj7 1 (sF u57 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_13 : Cj7 1 (sF u58 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_14 : Cj7 1 (sF u59 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_15 : Cj7 1 (sF (k1 235) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_1_16 : Cj7 1 (sF (k1 73) 1) := by decide +kernel
def Lj7_1 : List Sh := [(sB (k1 149) 1 u45 FF), (sB (k1 149) 1 u46 0), (sB (k1 93) 1 u47 FF), (sB (k1 93) 1 u48 0), (sB (k1 140) 1 u49 FF), (sB (k1 140) 1 u50 0), (sB (k1 16) 1 u51 FF), (sB (k1 16) 1 u52 0), (sB (k1 188) 1 u53 FF), ⟨(k1 188), 1, u54, 0, FF, FF, 1⟩, (sF u55 2), (sF u56 2), (sF u57 2), (sF u58 0), (sF u59 0), (sF (k1 235) 1), (sF (k1 73) 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_f_1 : mFull2 Lj7_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j7_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_2 2 14 1 p = false := by
  refine ⟨Lj7_1, j7_f_1, fun p hp => ?_⟩
  simp only [Lj7_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j7_1_0, j7_1_1, j7_1_2, j7_1_3, j7_1_4, j7_1_5, j7_1_6, j7_1_7, j7_1_8, j7_1_9, j7_1_10, j7_1_11, j7_1_12, j7_1_13, j7_1_14, j7_1_15, j7_1_16]
set_option maxHeartbeats 0 in lemma j7_2_0 : Cj7 2 (sB (k1 149) 1 u60 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_1 : Cj7 2 (sB (k1 149) 1 u61 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_2 : Cj7 2 (sF u62 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_3 : Cj7 2 (sF u63 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_4 : Cj7 2 (sF u64 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_5 : Cj7 2 (sF u65 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_6 : Cj7 2 (sF u66 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_7 : Cj7 2 (sF u67 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_8 : Cj7 2 (sF (k1 16) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_9 : Cj7 2 (sN u68 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_2_10 : Cj7 2 (sN u69 FF 1) := by decide +kernel
def Lj7_2 : List Sh := [(sB (k1 149) 1 u60 FF), (sB (k1 149) 1 u61 0), (sF u62 2), (sF u63 2), (sF u64 2), (sF u65 2), (sF u66 2), (sF u67 0), (sF (k1 16) 1), (sN u68 FF 1), (sN u69 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_f_2 : mFull2 Lj7_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j7_e_2 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_2 2 14 2 p = false := by
  refine ⟨Lj7_2, j7_f_2, fun p hp => ?_⟩
  simp only [Lj7_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j7_2_0, j7_2_1, j7_2_2, j7_2_3, j7_2_4, j7_2_5, j7_2_6, j7_2_7, j7_2_8, j7_2_9, j7_2_10]
set_option maxHeartbeats 0 in lemma j7_3_0 : Cj7 3 (sF u70 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_3_1 : Cj7 3 (sF u71 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_3_2 : Cj7 3 (sN u72 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_3_3 : Cj7 3 (sN u73 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j7_3_4 : Cj7 3 (sN u74 FF 1) := by decide +kernel
def Lj7_3 : List Sh := [(sF u70 2), (sF u71 2), (sN u72 FF 1), (sN u73 FF 1), (sN u74 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_f_3 : mFull2 Lj7_3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j7_e_3 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_2 2 14 3 p = false := by
  refine ⟨Lj7_3, j7_f_3, fun p hp => ?_⟩
  simp only [Lj7_3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [j7_3_0, j7_3_1, j7_3_2, j7_3_3, j7_3_4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_hi_0 : okT2 [] q1_2 2 15 [4, 5, 6] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_hi_1 : okT2 [] q1_2 2 15 [7, 8, 9] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_hi_2 : okT2 [] q1_2 2 15 [10, 11, 12] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j7_hi_3 : okT2 [] q1_2 2 15 [13, 14] = true := by decide +kernel
lemma i_j7 : Imp [] 2 15 := imp_ts2 (Or.inl rfl) j7_p j7_q iq1_2 (fun t ht => by
  have hh_0 := j7_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h4, h5, h6⟩ := hh_0
  have hh_1 := j7_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h7, h8, h9⟩ := hh_1
  have hh_2 := j7_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h10, h11, h12⟩ := hh_2
  have hh_3 := j7_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  obtain ⟨h13, h14⟩ := hh_3
  interval_cases t
  · exact j7_e_0
  · exact j7_e_1
  · exact j7_e_2
  · exact j7_e_3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
  · exact one2 h13
  · exact one2 h14
)
def q1_4 : List (ℕ × ℕ) := rt23.filter (fun e => [5, 12, 6, 20, 36, 68, 132, 260, 516, 7, 44, 140, 261, 532, 37, 52, 69, 70, 76, 84, 133, 268, 324, 517, 524, 38, 134, 148, 196, 262, 276, 388, 518, 548, 772, 100, 164, 292, 580, 644].contains e.1)
lemma iq1_4 : ∀ e ∈ q1_4, Imp [] e.1 e.2 := fun e he => i23 e (List.mem_of_mem_filter he)
abbrev Cj8 (t : ℕ) (s : Sh) := chk2 [] q1_4 4 14 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_p : pOk 4 q1_4 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_q : q1_4.all (fun x => Nat.ble 15 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_0 : Cj8 0 (sB (k1 189) 1 u75 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_1 : Cj8 0 (sB (k1 189) 1 u76 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_2 : Cj8 0 (sB (k1 233) 1 u77 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_3 : Cj8 0 (sB (k1 233) 1 u78 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_4 : Cj8 0 (sB (k1 61) 1 u79 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_5 : Cj8 0 (sB (k1 61) 1 u80 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_6 : Cj8 0 (sB (k1 188) 1 u81 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_7 : Cj8 0 (sB (k1 188) 1 u82 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_8 : Cj8 0 (sB (k1 234) 1 u83 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_9 : Cj8 0 (sB (k1 234) 1 u84 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_10 : Cj8 0 (sB (k1 152) 1 u85 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_11 : Cj8 0 (sB (k1 152) 1 u86 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_12 : Cj8 0 (sB (k1 219) 1 u87 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_13 : Cj8 0 ⟨(k1 219), 1, u88, 0, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_14 : Cj8 0 (sF (k1 13) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_15 : Cj8 0 (sF (k1 185) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_16 : Cj8 0 (sF u89 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_17 : Cj8 0 (sF u90 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_18 : Cj8 0 (sF u91 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_19 : Cj8 0 (sF u92 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_20 : Cj8 0 (sF u93 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_21 : Cj8 0 (sF (k1 76) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_22 : Cj8 0 (sF (k1 25) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_23 : Cj8 0 (sF (k1 40) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_0_24 : Cj8 0 (sF (k1 107) 1) := by decide +kernel
def Lj8_0 : List Sh := [(sB (k1 189) 1 u75 FF), (sB (k1 189) 1 u76 0), (sB (k1 233) 1 u77 FF), (sB (k1 233) 1 u78 0), (sB (k1 61) 1 u79 FF), (sB (k1 61) 1 u80 0), (sB (k1 188) 1 u81 FF), (sB (k1 188) 1 u82 0), (sB (k1 234) 1 u83 FF), (sB (k1 234) 1 u84 0), (sB (k1 152) 1 u85 FF), (sB (k1 152) 1 u86 0), (sB (k1 219) 1 u87 FF), ⟨(k1 219), 1, u88, 0, FF, FF, 1⟩, (sF (k1 13) 2), (sF (k1 185) 2), (sF u89 2), (sF u90 2), (sF u91 0), (sF u92 0), (sF u93 0), (sF (k1 76) 1), (sF (k1 25) 1), (sF (k1 40) 1), (sF (k1 107) 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_f_0 : mFull2 Lj8_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j8_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_4 4 14 0 p = false := by
  refine ⟨Lj8_0, j8_f_0, fun p hp => ?_⟩
  simp only [Lj8_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j8_0_0, j8_0_1, j8_0_2, j8_0_3, j8_0_4, j8_0_5, j8_0_6, j8_0_7, j8_0_8, j8_0_9, j8_0_10, j8_0_11, j8_0_12, j8_0_13, j8_0_14, j8_0_15, j8_0_16, j8_0_17, j8_0_18, j8_0_19, j8_0_20, j8_0_21, j8_0_22, j8_0_23, j8_0_24]
set_option maxHeartbeats 0 in lemma j8_1_0 : Cj8 1 (sB (k1 189) 1 u94 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_1 : Cj8 1 (sB (k1 189) 1 u95 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_2 : Cj8 1 (sB (k1 152) 1 u96 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_3 : Cj8 1 ⟨(k1 152), 1, u97, 0, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_4 : Cj8 1 (sF (k1 234) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_5 : Cj8 1 (sF (k1 76) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_6 : Cj8 1 (sF (k1 219) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_7 : Cj8 1 (sF u98 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_8 : Cj8 1 (sF u99 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_9 : Cj8 1 (sF u100 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_10 : Cj8 1 (sF u101 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_11 : Cj8 1 (sF u102 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_12 : Cj8 1 (sF u103 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_13 : Cj8 1 (sF (k1 61) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_14 : Cj8 1 (sF (k1 233) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_15 : Cj8 1 (sF (k1 188) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_16 : Cj8 1 (sF (k1 25) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_17 : Cj8 1 (sF (k1 40) 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_1_18 : Cj8 1 (sF (k1 107) 1) := by decide +kernel
def Lj8_1 : List Sh := [(sB (k1 189) 1 u94 FF), (sB (k1 189) 1 u95 0), (sB (k1 152) 1 u96 FF), ⟨(k1 152), 1, u97, 0, FF, FF, 1⟩, (sF (k1 234) 2), (sF (k1 76) 2), (sF (k1 219) 2), (sF u98 2), (sF u99 2), (sF u100 2), (sF u101 0), (sF u102 0), (sF u103 0), (sF (k1 61) 1), (sF (k1 233) 1), (sF (k1 188) 1), (sF (k1 25) 1), (sF (k1 40) 1), (sF (k1 107) 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_f_1 : mFull2 Lj8_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j8_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_4 4 14 1 p = false := by
  refine ⟨Lj8_1, j8_f_1, fun p hp => ?_⟩
  simp only [Lj8_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j8_1_0, j8_1_1, j8_1_2, j8_1_3, j8_1_4, j8_1_5, j8_1_6, j8_1_7, j8_1_8, j8_1_9, j8_1_10, j8_1_11, j8_1_12, j8_1_13, j8_1_14, j8_1_15, j8_1_16, j8_1_17, j8_1_18]
set_option maxHeartbeats 0 in lemma j8_2_0 : Cj8 2 (sB (k1 189) 1 u104 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_1 : Cj8 2 (sB (k1 189) 1 u105 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_2 : Cj8 2 (sF u106 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_3 : Cj8 2 (sF u107 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_4 : Cj8 2 (sF u108 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_5 : Cj8 2 (sF u109 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_6 : Cj8 2 (sF u110 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_7 : Cj8 2 (sF u111 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_8 : Cj8 2 (sF u112 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_9 : Cj8 2 (sF (k1 189) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_10 : Cj8 2 (sN u113 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_2_11 : Cj8 2 (sN u114 FF 1) := by decide +kernel
def Lj8_2 : List Sh := [(sB (k1 189) 1 u104 FF), (sB (k1 189) 1 u105 0), (sF u106 2), (sF u107 2), (sF u108 2), (sF u109 2), (sF u110 2), (sF u111 2), (sF u112 2), (sF (k1 189) 0), (sN u113 FF 1), (sN u114 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_f_2 : mFull2 Lj8_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j8_e_2 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_4 4 14 2 p = false := by
  refine ⟨Lj8_2, j8_f_2, fun p hp => ?_⟩
  simp only [Lj8_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j8_2_0, j8_2_1, j8_2_2, j8_2_3, j8_2_4, j8_2_5, j8_2_6, j8_2_7, j8_2_8, j8_2_9, j8_2_10, j8_2_11]
set_option maxHeartbeats 0 in lemma j8_3_0 : Cj8 3 (sF u115 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_3_1 : Cj8 3 (sF u116 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_3_2 : Cj8 3 (sN 0x2000400000000000 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_3_3 : Cj8 3 (sN u117 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j8_3_4 : Cj8 3 (sN u114 FF 1) := by decide +kernel
def Lj8_3 : List Sh := [(sF u115 2), (sF u116 2), (sN 0x2000400000000000 FF 1), (sN u117 FF 1), (sN u114 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_f_3 : mFull2 Lj8_3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j8_e_3 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_4 4 14 3 p = false := by
  refine ⟨Lj8_3, j8_f_3, fun p hp => ?_⟩
  simp only [Lj8_3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [j8_3_0, j8_3_1, j8_3_2, j8_3_3, j8_3_4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_hi_0 : okT2 [] q1_4 4 15 [4, 5, 6] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_hi_1 : okT2 [] q1_4 4 15 [7, 8, 9] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_hi_2 : okT2 [] q1_4 4 15 [10, 11, 12] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j8_hi_3 : okT2 [] q1_4 4 15 [13, 14] = true := by decide +kernel
lemma i_j8 : Imp [] 4 15 := imp_ts2 (Or.inl rfl) j8_p j8_q iq1_4 (fun t ht => by
  have hh_0 := j8_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h4, h5, h6⟩ := hh_0
  have hh_1 := j8_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h7, h8, h9⟩ := hh_1
  have hh_2 := j8_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h10, h11, h12⟩ := hh_2
  have hh_3 := j8_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  obtain ⟨h13, h14⟩ := hh_3
  interval_cases t
  · exact j8_e_0
  · exact j8_e_1
  · exact j8_e_2
  · exact j8_e_3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
  · exact one2 h13
  · exact one2 h14
)
def q1_8 : List (ℕ × ℕ) := rt23.filter (fun e => [10, 12, 9, 24, 40, 136, 72, 264, 520, 56, 74, 392, 25, 41, 76, 137, 152, 168, 200, 266, 268, 524, 73, 88, 104, 265, 280, 296, 328, 522, 536, 552, 521, 648, 776].contains e.1)
lemma iq1_8 : ∀ e ∈ q1_8, Imp [] e.1 e.2 := fun e he => i23 e (List.mem_of_mem_filter he)
abbrev Cj9 (t : ℕ) (s : Sh) := chk2 [] q1_8 8 14 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_p : pOk 8 q1_8 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_q : q1_8.all (fun x => Nat.ble 15 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_0 : Cj9 0 (sB (k1 32) 1 u118 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_1 : Cj9 0 (sB (k1 32) 1 u119 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_2 : Cj9 0 (sB (k1 16) 1 u120 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_3 : Cj9 0 ⟨(k1 16), 1, u121, 0, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_4 : Cj9 0 (sF u122 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_5 : Cj9 0 (sF u123 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_6 : Cj9 0 (sF u124 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_7 : Cj9 0 (sF u125 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_8 : Cj9 0 (sF u126 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_9 : Cj9 0 (sF u127 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_10 : Cj9 0 (sF u128 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_11 : Cj9 0 (sF u129 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_0_12 : Cj9 0 (sF 0x100010000 0) := by decide +kernel
def Lj9_0 : List Sh := [(sB (k1 32) 1 u118 FF), (sB (k1 32) 1 u119 0), (sB (k1 16) 1 u120 FF), ⟨(k1 16), 1, u121, 0, FF, FF, 1⟩, (sF u122 2), (sF u123 2), (sF u124 2), (sF u125 2), (sF u126 2), (sF u127 2), (sF u128 2), (sF u129 2), (sF 0x100010000 0)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_f_0 : mFull2 Lj9_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j9_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_8 8 14 0 p = false := by
  refine ⟨Lj9_0, j9_f_0, fun p hp => ?_⟩
  simp only [Lj9_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j9_0_0, j9_0_1, j9_0_2, j9_0_3, j9_0_4, j9_0_5, j9_0_6, j9_0_7, j9_0_8, j9_0_9, j9_0_10, j9_0_11, j9_0_12]
set_option maxHeartbeats 0 in lemma j9_1_0 : Cj9 1 (sF (k1 16) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_1 : Cj9 1 (sF u130 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_2 : Cj9 1 (sF u131 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_3 : Cj9 1 (sF u132 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_4 : Cj9 1 (sF u133 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_5 : Cj9 1 (sF u134 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_6 : Cj9 1 (sF u135 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_7 : Cj9 1 ⟨(k1 32), 0, FF, FF, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_1_8 : Cj9 1 (sF (k1 32) 1) := by decide +kernel
def Lj9_1 : List Sh := [(sF (k1 16) 2), (sF u130 2), (sF u131 2), (sF u132 2), (sF u133 2), (sF u134 2), (sF u135 2), ⟨(k1 32), 0, FF, FF, FF, FF, 1⟩, (sF (k1 32) 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_f_1 : mFull2 Lj9_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j9_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_8 8 14 1 p = false := by
  refine ⟨Lj9_1, j9_f_1, fun p hp => ?_⟩
  simp only [Lj9_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j9_1_0, j9_1_1, j9_1_2, j9_1_3, j9_1_4, j9_1_5, j9_1_6, j9_1_7, j9_1_8]
set_option maxHeartbeats 0 in lemma j9_2_0 : Cj9 2 (sF u136 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_2_1 : Cj9 2 (sF u137 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_2_2 : Cj9 2 (sF u138 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_2_3 : Cj9 2 (sF u139 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_2_4 : Cj9 2 (sF u140 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_2_5 : Cj9 2 (sN u141 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_2_6 : Cj9 2 (sN u142 FF 1) := by decide +kernel
def Lj9_2 : List Sh := [(sF u136 2), (sF u137 2), (sF u138 2), (sF u139 2), (sF u140 2), (sN u141 FF 1), (sN u142 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_f_2 : mFull2 Lj9_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j9_e_2 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_8 8 14 2 p = false := by
  refine ⟨Lj9_2, j9_f_2, fun p hp => ?_⟩
  simp only [Lj9_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j9_2_0, j9_2_1, j9_2_2, j9_2_3, j9_2_4, j9_2_5, j9_2_6]
set_option maxHeartbeats 0 in lemma j9_3_0 : Cj9 3 (sF FF 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_3_1 : Cj9 3 (sN u143 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j9_3_2 : Cj9 3 (sN u144 FF 1) := by decide +kernel
def Lj9_3 : List Sh := [(sF FF 2), (sN u143 FF 1), (sN u144 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_f_3 : mFull2 Lj9_3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j9_e_3 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_8 8 14 3 p = false := by
  refine ⟨Lj9_3, j9_f_3, fun p hp => ?_⟩
  simp only [Lj9_3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [j9_3_0, j9_3_1, j9_3_2]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_hi_0 : okT2 [] q1_8 8 15 [4, 5, 6] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_hi_1 : okT2 [] q1_8 8 15 [7, 8, 9] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_hi_2 : okT2 [] q1_8 8 15 [10, 11, 12] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j9_hi_3 : okT2 [] q1_8 8 15 [13, 14] = true := by decide +kernel
lemma i_j9 : Imp [] 8 15 := imp_ts2 (Or.inl rfl) j9_p j9_q iq1_8 (fun t ht => by
  have hh_0 := j9_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h4, h5, h6⟩ := hh_0
  have hh_1 := j9_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h7, h8, h9⟩ := hh_1
  have hh_2 := j9_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h10, h11, h12⟩ := hh_2
  have hh_3 := j9_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  obtain ⟨h13, h14⟩ := hh_3
  interval_cases t
  · exact j9_e_0
  · exact j9_e_1
  · exact j9_e_2
  · exact j9_e_3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
  · exact one2 h13
  · exact one2 h14
)
def q1_16 : List (ℕ × ℕ) := rt23.filter (fun e => [17, 18, 20, 24, 48, 80, 144, 272, 528, 19, 21, 56, 26, 28, 82, 532, 22, 25, 49, 50, 52, 84, 152, 530, 560, 81, 88, 112, 145, 146, 148, 176, 208, 273, 274, 276, 280, 304, 336, 400, 529, 536, 784, 592, 656].contains e.1)
lemma iq1_16 : ∀ e ∈ q1_16, Imp [] e.1 e.2 := fun e he => i23 e (List.mem_of_mem_filter he)
abbrev Cj10 (t : ℕ) (s : Sh) := chk2 [] q1_16 16 14 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_p : pOk 16 q1_16 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_q : q1_16.all (fun x => Nat.ble 15 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_0 : Cj10 0 (sB (k1 21) 1 u145 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_1 : Cj10 0 (sB (k1 21) 1 u146 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_2 : Cj10 0 (sB (k1 21) 1 u147 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_3 : Cj10 0 (sB (k1 45) 1 u148 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_4 : Cj10 0 (sB (k1 45) 1 u149 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_5 : Cj10 0 (sB (k1 4) 1 u150 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_6 : Cj10 0 (sB (k1 4) 1 u151 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_7 : Cj10 0 (sB (k1 37) 1 u152 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_8 : Cj10 0 (sB (k1 37) 1 u153 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_9 : Cj10 0 (sB (k1 233) 1 u154 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_10 : Cj10 0 (sB (k1 233) 1 u155 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_11 : Cj10 0 (sB (k1 233) 1 u156 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_12 : Cj10 0 (sB (k1 136) 1 u157 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_13 : Cj10 0 (sB (k1 136) 1 u158 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_14 : Cj10 0 (sB (k1 136) 1 u159 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_15 : Cj10 0 (sB (k1 202) 1 u160 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_16 : Cj10 0 (sB (k1 202) 1 u161 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_17 : Cj10 0 (sB (k1 3) 1 u162 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_18 : Cj10 0 (sB (k1 3) 1 u163 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_19 : Cj10 0 (sB (k1 186) 1 u164 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_20 : Cj10 0 (sB (k1 186) 1 u165 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_21 : Cj10 0 (sB (k1 145) 1 u166 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_22 : Cj10 0 (sB (k1 145) 1 u167 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_23 : Cj10 0 (sB (k1 93) 1 u168 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_24 : Cj10 0 (sB (k1 93) 1 u169 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_25 : Cj10 0 (sB (k1 93) 1 u170 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_26 : Cj10 0 (sB (k1 93) 1 u171 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_27 : Cj10 0 (sB (k1 52) 1 u172 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_28 : Cj10 0 (sB (k1 52) 1 u173 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_29 : Cj10 0 (sB (k1 52) 1 u174 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_30 : Cj10 0 (sB (k1 52) 1 u175 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_31 : Cj10 0 (sB (k1 118) 1 u176 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_32 : Cj10 0 (sB (k1 118) 1 u177 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_33 : Cj10 0 (sB (k1 118) 1 u178 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_34 : Cj10 0 (sB (k1 118) 1 u179 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_35 : Cj10 0 (sB (k1 235) 0 u180 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_36 : Cj10 0 (sB (k1 235) 0 u181 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_37 : Cj10 0 (sB (k1 235) 1 u182 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_38 : Cj10 0 (sB (k1 235) 1 u183 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_39 : Cj10 0 (sB (k1 235) 1 u184 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_40 : Cj10 0 ⟨(k1 235), 1, u185, 0, FF, FF, 1⟩ := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_41 : Cj10 0 (sB (k1 62) 1 u186 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_42 : Cj10 0 (sB (k1 62) 1 u187 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_43 : Cj10 0 (sB (k1 62) 1 u188 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_44 : Cj10 0 (sB (k1 62) 1 u189 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_45 : Cj10 0 (sB (k1 62) 1 u190 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_46 : Cj10 0 (sF (k1 78) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_47 : Cj10 0 (sF (k1 177) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_48 : Cj10 0 (sF (k1 134) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_49 : Cj10 0 (sF (k1 70) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_50 : Cj10 0 (sF (k1 86) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_51 : Cj10 0 (sF u191 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_52 : Cj10 0 (sF u192 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_53 : Cj10 0 (sF u193 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_54 : Cj10 0 (sF u194 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_55 : Cj10 0 (sF u195 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_56 : Cj10 0 (sF u196 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_57 : Cj10 0 (sF u197 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_58 : Cj10 0 (sF u198 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_0_59 : Cj10 0 (sF u199 0) := by decide +kernel
def Lj10_0 : List Sh := [(sB (k1 21) 1 u145 FF), (sB (k1 21) 1 u146 0), (sB (k1 21) 1 u147 0), (sB (k1 45) 1 u148 FF), (sB (k1 45) 1 u149 0), (sB (k1 4) 1 u150 FF), (sB (k1 4) 1 u151 0), (sB (k1 37) 1 u152 FF), (sB (k1 37) 1 u153 0), (sB (k1 233) 1 u154 FF), (sB (k1 233) 1 u155 0), (sB (k1 233) 1 u156 0), (sB (k1 136) 1 u157 FF), (sB (k1 136) 1 u158 0), (sB (k1 136) 1 u159 0), (sB (k1 202) 1 u160 FF), (sB (k1 202) 1 u161 0), (sB (k1 3) 1 u162 FF), (sB (k1 3) 1 u163 0), (sB (k1 186) 1 u164 FF), (sB (k1 186) 1 u165 0), (sB (k1 145) 1 u166 FF), (sB (k1 145) 1 u167 0), (sB (k1 93) 1 u168 FF), (sB (k1 93) 1 u169 0), (sB (k1 93) 1 u170 0), (sB (k1 93) 1 u171 0), (sB (k1 52) 1 u172 FF), (sB (k1 52) 1 u173 0), (sB (k1 52) 1 u174 0), (sB (k1 52) 1 u175 0), (sB (k1 118) 1 u176 FF), (sB (k1 118) 1 u177 0), (sB (k1 118) 1 u178 0), (sB (k1 118) 1 u179 0), (sB (k1 235) 0 u180 FF), (sB (k1 235) 0 u181 0), (sB (k1 235) 1 u182 FF), (sB (k1 235) 1 u183 0), (sB (k1 235) 1 u184 0), ⟨(k1 235), 1, u185, 0, FF, FF, 1⟩, (sB (k1 62) 1 u186 FF), (sB (k1 62) 1 u187 0), (sB (k1 62) 1 u188 0), (sB (k1 62) 1 u189 0), (sB (k1 62) 1 u190 0), (sF (k1 78) 2), (sF (k1 177) 2), (sF (k1 134) 2), (sF (k1 70) 2), (sF (k1 86) 2), (sF u191 2), (sF u192 2), (sF u193 2), (sF u194 2), (sF u195 2), (sF u196 2), (sF u197 0), (sF u198 0), (sF u199 0)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_f_0 : mFull2 Lj10_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j10_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_16 16 14 0 p = false := by
  refine ⟨Lj10_0, j10_f_0, fun p hp => ?_⟩
  simp only [Lj10_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j10_0_0, j10_0_1, j10_0_2, j10_0_3, j10_0_4, j10_0_5, j10_0_6, j10_0_7, j10_0_8, j10_0_9, j10_0_10, j10_0_11, j10_0_12, j10_0_13, j10_0_14, j10_0_15, j10_0_16, j10_0_17, j10_0_18, j10_0_19, j10_0_20, j10_0_21, j10_0_22, j10_0_23, j10_0_24, j10_0_25, j10_0_26, j10_0_27, j10_0_28, j10_0_29, j10_0_30, j10_0_31, j10_0_32, j10_0_33, j10_0_34, j10_0_35, j10_0_36, j10_0_37, j10_0_38, j10_0_39, j10_0_40, j10_0_41, j10_0_42, j10_0_43, j10_0_44, j10_0_45, j10_0_46, j10_0_47, j10_0_48, j10_0_49, j10_0_50, j10_0_51, j10_0_52, j10_0_53, j10_0_54, j10_0_55, j10_0_56, j10_0_57, j10_0_58, j10_0_59]
set_option maxHeartbeats 0 in lemma j10_1_0 : Cj10 1 (sB (k1 21) 1 u200 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_1 : Cj10 1 (sB (k1 21) 1 u201 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_2 : Cj10 1 (sB (k1 93) 1 u202 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_3 : Cj10 1 (sB (k1 93) 1 u203 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_4 : Cj10 1 (sB (k1 52) 1 u204 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_5 : Cj10 1 (sB (k1 52) 1 u205 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_6 : Cj10 1 (sB (k1 118) 1 u206 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_7 : Cj10 1 (sB (k1 118) 1 u207 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_8 : Cj10 1 (sB (k1 235) 1 u208 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_9 : Cj10 1 (sB (k1 235) 1 u209 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_10 : Cj10 1 (sB (k1 62) 1 u210 FF) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_11 : Cj10 1 (sB (k1 62) 1 u211 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_12 : Cj10 1 (sF (k1 233) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_13 : Cj10 1 (sF (k1 136) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_14 : Cj10 1 (sF u212 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_15 : Cj10 1 (sF u213 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_16 : Cj10 1 (sF u214 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_17 : Cj10 1 (sF u215 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_18 : Cj10 1 (sF u216 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_19 : Cj10 1 (sF u217 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_20 : Cj10 1 (sF u218 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_21 : Cj10 1 (sF u219 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_22 : Cj10 1 (sF u220 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_23 : Cj10 1 (sF u221 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_24 : Cj10 1 (sF u222 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_25 : Cj10 1 (sF (k1 235) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_26 : Cj10 1 (sF (k1 93) 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_27 : Cj10 1 (sF 0x4010000000000000 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_28 : Cj10 1 (sF u223 0) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_1_29 : Cj10 1 (sN FF FF 1) := by decide +kernel
def Lj10_1 : List Sh := [(sB (k1 21) 1 u200 FF), (sB (k1 21) 1 u201 0), (sB (k1 93) 1 u202 FF), (sB (k1 93) 1 u203 0), (sB (k1 52) 1 u204 FF), (sB (k1 52) 1 u205 0), (sB (k1 118) 1 u206 FF), (sB (k1 118) 1 u207 0), (sB (k1 235) 1 u208 FF), (sB (k1 235) 1 u209 0), (sB (k1 62) 1 u210 FF), (sB (k1 62) 1 u211 0), (sF (k1 233) 2), (sF (k1 136) 2), (sF u212 2), (sF u213 2), (sF u214 2), (sF u215 2), (sF u216 2), (sF u217 2), (sF u218 2), (sF u219 2), (sF u220 2), (sF u221 2), (sF u222 2), (sF (k1 235) 0), (sF (k1 93) 0), (sF 0x4010000000000000 0), (sF u223 0), (sN FF FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_f_1 : mFull2 Lj10_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j10_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_16 16 14 1 p = false := by
  refine ⟨Lj10_1, j10_f_1, fun p hp => ?_⟩
  simp only [Lj10_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j10_1_0, j10_1_1, j10_1_2, j10_1_3, j10_1_4, j10_1_5, j10_1_6, j10_1_7, j10_1_8, j10_1_9, j10_1_10, j10_1_11, j10_1_12, j10_1_13, j10_1_14, j10_1_15, j10_1_16, j10_1_17, j10_1_18, j10_1_19, j10_1_20, j10_1_21, j10_1_22, j10_1_23, j10_1_24, j10_1_25, j10_1_26, j10_1_27, j10_1_28, j10_1_29]
set_option maxHeartbeats 0 in lemma j10_2_0 : Cj10 2 (sF (k1 21) 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_1 : Cj10 2 (sF u224 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_2 : Cj10 2 (sF u225 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_3 : Cj10 2 (sF u226 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_4 : Cj10 2 (sF u227 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_5 : Cj10 2 (sF u228 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_6 : Cj10 2 (sF u229 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_7 : Cj10 2 (sF u230 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_8 : Cj10 2 (sF u231 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_9 : Cj10 2 (sF u232 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_10 : Cj10 2 (sF u233 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_11 : Cj10 2 (sN u234 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_2_12 : Cj10 2 (sN u235 FF 1) := by decide +kernel
def Lj10_2 : List Sh := [(sF (k1 21) 2), (sF u224 2), (sF u225 2), (sF u226 2), (sF u227 2), (sF u228 2), (sF u229 2), (sF u230 2), (sF u231 2), (sF u232 2), (sF u233 2), (sN u234 FF 1), (sN u235 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_f_2 : mFull2 Lj10_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j10_e_2 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_16 16 14 2 p = false := by
  refine ⟨Lj10_2, j10_f_2, fun p hp => ?_⟩
  simp only [Lj10_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [j10_2_0, j10_2_1, j10_2_2, j10_2_3, j10_2_4, j10_2_5, j10_2_6, j10_2_7, j10_2_8, j10_2_9, j10_2_10, j10_2_11, j10_2_12]
set_option maxHeartbeats 0 in lemma j10_3_0 : Cj10 3 (sF u236 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_3_1 : Cj10 3 (sF u237 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_3_2 : Cj10 3 (sN u238 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_3_3 : Cj10 3 (sN u239 FF 1) := by decide +kernel
set_option maxHeartbeats 0 in lemma j10_3_4 : Cj10 3 (sN u240 FF 1) := by decide +kernel
def Lj10_3 : List Sh := [(sF u236 2), (sF u237 2), (sN u238 FF 1), (sN u239 FF 1), (sN u240 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_f_3 : mFull2 Lj10_3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j10_e_3 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_16 16 14 3 p = false := by
  refine ⟨Lj10_3, j10_f_3, fun p hp => ?_⟩
  simp only [Lj10_3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [j10_3_0, j10_3_1, j10_3_2, j10_3_3, j10_3_4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_hi_0 : okT2 [] q1_16 16 15 [4, 5, 6] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_hi_1 : okT2 [] q1_16 16 15 [7, 8, 9] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_hi_2 : okT2 [] q1_16 16 15 [10, 11, 12] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j10_hi_3 : okT2 [] q1_16 16 15 [13, 14] = true := by decide +kernel
lemma i_j10 : Imp [] 16 15 := imp_ts2 (Or.inl rfl) j10_p j10_q iq1_16 (fun t ht => by
  have hh_0 := j10_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h4, h5, h6⟩ := hh_0
  have hh_1 := j10_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h7, h8, h9⟩ := hh_1
  have hh_2 := j10_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h10, h11, h12⟩ := hh_2
  have hh_3 := j10_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  obtain ⟨h13, h14⟩ := hh_3
  interval_cases t
  · exact j10_e_0
  · exact j10_e_1
  · exact j10_e_2
  · exact j10_e_3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
  · exact one2 h13
  · exact one2 h14
)
def q1_256 : List (ℕ × ℕ) := rt23.filter (fun e => [257, 258, 260, 264, 272, 320, 384, 288, 768, 261, 322, 392, 259, 266, 268, 324, 448, 262, 265, 273, 274, 276, 280, 296, 304, 321, 328, 336, 385, 386, 388, 400, 772, 784, 289, 290, 292, 352, 416, 769, 770, 776, 800, 832, 896].contains e.1)
lemma iq1_256 : ∀ e ∈ q1_256, Imp [] e.1 e.2 := fun e he => i23 e (List.mem_of_mem_filter he)
abbrev Cj11 (t : ℕ) (s : Sh) := chk2 [] q1_256 256 13 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_p : pOk 256 q1_256 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_q : q1_256.all (fun x => Nat.ble 14 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma j11_0_0 : Cj11 0 (sF u241 2) := by decide +kernel
set_option maxHeartbeats 0 in lemma j11_0_1 : Cj11 0 ⟨u242, 2, FF, FF, FF, FF, 1⟩ := by decide +kernel
def Lj11_0 : List Sh := [(sF u241 2), ⟨u242, 2, FF, FF, FF, FF, 1⟩]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_f_0 : mFull2 Lj11_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma j11_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] q1_256 256 13 0 p = false := by
  refine ⟨Lj11_0, j11_f_0, fun p hp => ?_⟩
  simp only [Lj11_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  exacts [j11_0_0, j11_0_1]
set_option maxHeartbeats 0 in lemma j11_1 : Cj11 1 shFull := by decide +kernel
set_option maxHeartbeats 0 in lemma j11_2 : Cj11 2 shFull := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_hi_0 : okT2 [] q1_256 256 14 [3, 4, 5] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_hi_1 : okT2 [] q1_256 256 14 [6, 7, 8] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_hi_2 : okT2 [] q1_256 256 14 [9, 10, 11] = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem j11_hi_3 : okT2 [] q1_256 256 14 [12, 13] = true := by decide +kernel
lemma i_j11 : Imp [] 256 14 := imp_ts2 (Or.inl rfl) j11_p j11_q iq1_256 (fun t ht => by
  have hh_0 := j11_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h3, h4, h5⟩ := hh_0
  have hh_1 := j11_hi_1
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_1
  obtain ⟨h6, h7, h8⟩ := hh_1
  have hh_2 := j11_hi_2
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_2
  obtain ⟨h9, h10, h11⟩ := hh_2
  have hh_3 := j11_hi_3
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_3
  obtain ⟨h12, h13⟩ := hh_3
  interval_cases t
  · exact j11_e_0
  · exact one2 j11_1
  · exact one2 j11_2
  · exact one2 h3
  · exact one2 h4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
  · exact one2 h13
)
lemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := apI (okAll (T := rt23) r1_0 i23) (apI (singI i_j7) (apI (singI i_j8) (apI (singI i_j9) (apI (singI i_j10) (singI i_j11)))))
lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3
lemma irR : ∀ e ∈ rtR, Imp [] e.1 e.2 := fun e he => ir e (List.mem_of_mem_filter he)
def prep0L : ℕ := bigNat_0
def prep0M : ℕ := bigNat_24
def prep0G : ℕ := bigNat_25
def prep0B : ℕ := bigNat_26
def prep0V : List W := [⟨bigNat_12, bigNat_14, 0x0, bigNat_14, 3⟩, ⟨bigNat_10, bigNat_15, 0x0, bigNat_15, 3⟩, ⟨bigNat_4, bigNat_16, 0x0, bigNat_16, 3⟩, ⟨bigNat_3, bigNat_17, 0x0, bigNat_17, 3⟩, ⟨bigNat_9, bigNat_18, 0x0, bigNat_18, 3⟩, ⟨bigNat_6, bigNat_19, 0x0, bigNat_19, 3⟩, ⟨bigNat_11, bigNat_20, 0x0, bigNat_20, 3⟩, ⟨bigNat_8, bigNat_21, 0x0, bigNat_21, 3⟩, ⟨bigNat_5, bigNat_22, 0x0, bigNat_22, 3⟩, ⟨bigNat_7, bigNat_23, 0x0, bigNat_23, 3⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prep0_l_ok : lz 0 = prep0L := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prep0_m_ok : mz 0 = prep0M := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prep0_g_ok : pL (rtR.map fun _ => 16) = prep0G := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prep0_b_ok : pL (rtR.map fun e => 16 + (16 - e.2)) = prep0B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prep0_v_ok : avl (PZ rtR) (mz 0) (rawL []) = prep0V := by decide +kernel
lemma prep0_chk_prep (t H ph : ℕ) :
    chk [] rtR 0 16 t H ph =
      frc prep0V (fun v => st prep0L fun l => st prep0M fun m => st prep0G fun g => st prep0B fun B =>
        anySub (pos t) l v 0 (fun r => startv l m g B 16 t 0 H ph r)) := by
  simp only [chk, frc_eq, st_eq, pwr, List.map_nil, List.headD_nil]
  rw [prep0_v_ok, prep0_l_ok, prep0_m_ok, prep0_g_ok, prep0_b_ok]
lemma prep0_okT_prep (ts : List ℕ) :
    okT [] rtR 0 17 ts =
      frc prep0V (fun v => st prep0L fun l => st prep0M fun m => st prep0G fun g => st prep0B fun B =>
        ts.all (fun t => !anySub (pos t) l v 0 (fun r => startv l m g B 16 t 0 FF 1 r))) := by
  simp only [okT, show 17 - 1 = 16 by rfl, prep0_chk_prep, frc_eq, st_eq]
lemma prep0_chk2_prep (t : ℕ) (sh : Sh) :
    chk2 [] rtR 0 16 t sh =
      frc prep0V (fun v => st prep0L fun l => st prep0M fun m => st prep0G fun g => st prep0B fun B =>
        frcSh sh fun sh => anySub (pos t) l v 0 (fun r => startv2 l m g B 16 t 0 sh r)) := by
  simp only [chk2, frc_eq, frcSh_eq, st_eq, pwr, List.map_nil, List.headD_nil]
  rw [prep0_v_ok, prep0_l_ok, prep0_m_ok, prep0_g_ok, prep0_b_ok]
lemma prep0_go (t : ℕ) (sh : Sh)
    (h : frc prep0V (fun v => st prep0L fun l => st prep0M fun m => st prep0G fun g => st prep0B fun B =>
      frcSh sh fun sh => anySub (pos t) l v 0 (fun r => startv2 l m g B 16 t 0 sh r)) = false) :
    chk2 [] rtR 0 16 t sh = false := by
  rw [prep0_chk2_prep]; exact h
lemma prep0_okT2_prep (ts : List ℕ) :
    okT2 [] rtR 0 17 ts =
      frc prep0V (fun v => st prep0L fun l => st prep0M fun m => st prep0G fun g => st prep0B fun B =>
        frcSh shFull fun sh => ts.all (fun t => !anySub (pos t) l v 0 (fun r => startv2 l m g B 16 t 0 sh r))) := by
  simp only [okT2, show 17 - 1 = 16 by rfl, prep0_chk2_prep, frc_eq, frcSh_eq, st_eq]
abbrev g0 := prep0_go
abbrev Cz (t : ℕ) (s : Sh) := chk2 [] rtR 0 16 t s = false
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_p : pOk 0 rtR = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_q : rtR.all (fun x => Nat.ble 17 (x.2 + 16)) = true := by decide +kernel
set_option maxHeartbeats 0 in lemma z_0_0 : Cz 0 (sB (k1 113) 1 u243 FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_1 : Cz 0 (sB (k1 113) 1 u244 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_2 : Cz 0 (sB (k1 113) 1 u245 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_3 : Cz 0 (sB (k1 113) 1 u246 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_4 : Cz 0 (sB (k1 113) 1 u247 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_5 : Cz 0 (sB (k1 113) 1 u248 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_6 : Cz 0 (sB (k1 226) 1 u249 FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_7 : Cz 0 (sB (k1 226) 1 u250 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_8 : Cz 0 (sB (k1 226) 1 u251 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_9 : Cz 0 (sB (k1 226) 1 u252 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_10 : Cz 0 (sB (k1 226) 1 u253 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_11 : Cz 0 (sB (k1 94) 1 (k1 111) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_12 : Cz 0 (sB (k1 94) 1 (k1 38) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_13 : Cz 0 (sB (k1 94) 1 (k1 224) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_14 : Cz 0 (sB (k1 94) 1 (k1 92) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_15 : Cz 0 (sB (k1 94) 1 (k1 57) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_16 : Cz 0 (sB (k1 94) 1 (k1 22) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_17 : Cz 0 (sB (k1 94) 1 (k1 164) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_18 : Cz 0 (sB (k1 94) 1 u251 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_19 : Cz 0 (sB (k1 94) 1 u254 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_20 : Cz 0 (sB (k1 94) 1 u255 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_21 : Cz 0 (sB (k1 94) 1 u256 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_22 : Cz 0 (sB (k1 94) 1 u257 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_23 : Cz 0 (sB (k1 94) 1 u258 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_24 : Cz 0 (sB (k1 94) 1 u259 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_25 : Cz 0 (sB (k1 24) 1 u260 FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_26 : Cz 0 (sB (k1 24) 1 u261 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_27 : Cz 0 (sB (k1 24) 1 u262 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_28 : Cz 0 (sB (k1 24) 1 u263 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_29 : Cz 0 (sB (k1 41) 1 (k1 38) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_30 : Cz 0 (sB (k1 41) 1 u264 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_31 : Cz 0 (sB (k1 41) 1 u265 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_32 : Cz 0 (sB (k1 41) 1 u266 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_33 : Cz 0 (sB (k1 41) 1 u267 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_34 : Cz 0 (sB (k1 41) 1 u268 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_35 : Cz 0 (sB (k1 41) 1 u269 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_36 : Cz 0 (sB (k1 41) 1 u270 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_37 : Cz 0 (sB (k1 57) 1 (k1 224) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_38 : Cz 0 (sB (k1 57) 1 (k1 92) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_39 : Cz 0 (sB (k1 57) 1 (k1 94) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_40 : Cz 0 (sB (k1 57) 1 (k1 164) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_41 : Cz 0 (sB (k1 57) 1 u249 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_42 : Cz 0 (sB (k1 57) 1 u271 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_43 : Cz 0 (sB (k1 57) 1 u272 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_44 : Cz 0 (sB (k1 57) 1 u273 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_45 : Cz 0 (sB (k1 57) 1 0x10000000010 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_46 : Cz 0 (sB (k1 57) 1 u274 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_47 : Cz 0 (sB (k1 57) 1 u275 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_48 : Cz 0 (sB (k1 164) 1 (k1 94) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_49 : Cz 0 (sB (k1 164) 1 (k1 92) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_50 : Cz 0 (sB (k1 164) 1 (k1 224) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_51 : Cz 0 (sB (k1 164) 1 (k1 57) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_52 : Cz 0 (sB (k1 164) 1 0x20000400000 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_53 : Cz 0 (sB (k1 164) 1 u276 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_54 : Cz 0 (sB (k1 164) 1 u277 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_55 : Cz 0 (sB (k1 164) 1 u278 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_56 : Cz 0 (sB (k1 164) 1 u279 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_57 : Cz 0 (sB (k1 111) 0 (k1 38) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_58 : Cz 0 (sB (k1 111) 0 u280 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_59 : Cz 0 (sB (k1 111) 0 u281 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_60 : Cz 0 (sB (k1 111) 0 u282 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_61 : Cz 0 (sB (k1 111) 0 u283 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_62 : Cz 0 (sB (k1 111) 0 u284 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_63 : Cz 0 (sB (k1 111) 0 u285 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_64 : Cz 0 (sB (k1 111) 1 (k1 38) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_65 : Cz 0 (sB (k1 111) 1 (k1 94) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_66 : Cz 0 (sB (k1 111) 1 (k1 224) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_67 : Cz 0 (sB (k1 111) 1 u286 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_68 : Cz 0 (sB (k1 111) 1 u287 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_69 : Cz 0 (sB (k1 111) 1 u288 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_70 : Cz 0 (sB (k1 111) 1 0x8000100000800 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_71 : Cz 0 (sB (k1 111) 1 u289 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_72 : Cz 0 (sB (k1 111) 1 u290 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_73 : Cz 0 (sB (k1 38) 0 (k1 94) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_74 : Cz 0 (sB (k1 38) 0 u291 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_75 : Cz 0 (sB (k1 38) 0 u292 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_76 : Cz 0 (sB (k1 38) 0 u293 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_77 : Cz 0 (sB (k1 38) 1 (k1 111) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_78 : Cz 0 (sB (k1 38) 1 u294 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_79 : Cz 0 (sB (k1 38) 1 u295 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_80 : Cz 0 (sB (k1 38) 1 u296 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_81 : Cz 0 (sB (k1 38) 1 u297 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_82 : Cz 0 (sB (k1 38) 1 u298 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_83 : Cz 0 (sB (k1 38) 1 0x200010001080000 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_84 : Cz 0 (sB (k1 207) 1 (k1 111) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_85 : Cz 0 (sB (k1 207) 1 u299 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_86 : Cz 0 (sB (k1 207) 1 u300 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_87 : Cz 0 (sB (k1 207) 1 u301 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_88 : Cz 0 (sB (k1 207) 1 u302 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_89 : Cz 0 (sB (k1 207) 1 u303 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_90 : Cz 0 (sB (k1 224) 0 u304 FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_91 : Cz 0 (sB (k1 224) 0 u305 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_92 : Cz 0 (sB (k1 224) 1 (k1 92) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_93 : Cz 0 (sB (k1 224) 1 (k1 94) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_94 : Cz 0 (sB (k1 224) 1 (k1 57) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_95 : Cz 0 (sB (k1 224) 1 (k1 164) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_96 : Cz 0 (sB (k1 224) 1 (k1 22) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_97 : Cz 0 (sB (k1 224) 1 (k1 111) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_98 : Cz 0 (sB (k1 224) 1 (k1 75) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_99 : Cz 0 (sB (k1 224) 1 u306 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_100 : Cz 0 (sB (k1 224) 1 u307 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_101 : Cz 0 (sB (k1 224) 1 u308 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_102 : Cz 0 (sB (k1 224) 1 u309 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_103 : Cz 0 (sB (k1 224) 1 u310 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_104 : Cz 0 (sB (k1 224) 1 (k1 84) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_105 : Cz 0 (sB (k1 224) 1 (k1 48) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_106 : Cz 0 (sB (k1 224) 1 (k1 27) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_107 : Cz 0 (sB (k1 224) 1 u311 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_108 : Cz 0 (sB (k1 75) 1 (k1 111) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_109 : Cz 0 (sB (k1 75) 1 u312 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_110 : Cz 0 (sB (k1 75) 1 u286 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_111 : Cz 0 (sB (k1 75) 1 0x200024000000000 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_112 : Cz 0 (sB (k1 75) 1 u313 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_113 : Cz 0 (sB (k1 75) 1 u314 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_114 : Cz 0 (sB (k1 92) 1 (k1 224) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_115 : Cz 0 (sB (k1 92) 1 (k1 94) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_116 : Cz 0 (sB (k1 92) 1 (k1 111) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_117 : Cz 0 (sB (k1 92) 1 (k1 164) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_118 : Cz 0 (sB (k1 92) 1 (k1 57) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_119 : Cz 0 (sB (k1 92) 1 (k1 22) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_120 : Cz 0 (sB (k1 92) 1 (k1 207) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_121 : Cz 0 (sB (k1 92) 1 u315 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_122 : Cz 0 (sB (k1 92) 1 u316 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_123 : Cz 0 (sB (k1 92) 1 u317 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_124 : Cz 0 (sB (k1 92) 1 (k1 102) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_125 : Cz 0 (sB (k1 92) 1 (k1 86) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_126 : Cz 0 (sB (k1 92) 1 (k1 76) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_127 : Cz 0 (sB (k1 92) 1 (k1 40) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_128 : Cz 0 (sB (k1 92) 1 (k1 19) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_129 : Cz 0 (sB (k1 92) 1 u318 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_130 : Cz 0 (sB (k1 92) 1 u319 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_131 : Cz 0 (sB (k1 22) 1 (k1 92) FF) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_132 : Cz 0 (sB (k1 22) 1 (k1 94) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_133 : Cz 0 (sB (k1 22) 1 (k1 224) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_134 : Cz 0 (sB (k1 22) 1 (k1 38) 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_135 : Cz 0 (sB (k1 22) 1 u320 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_136 : Cz 0 (sB (k1 22) 1 u321 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_137 : Cz 0 (sB (k1 22) 1 u322 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_138 : Cz 0 (sB (k1 22) 1 u323 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_139 : Cz 0 (sB (k1 22) 1 u324 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_140 : Cz 0 ⟨u325, 2, FF, FF, FF, FF, 1⟩ := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_141 : Cz 0 (sF u326 0) := g0 0 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_0_142 : Cz 0 (sF u264 0) := g0 0 _ (by decide +kernel)
def Lz_0 : List Sh := [(sB (k1 113) 1 u243 FF), (sB (k1 113) 1 u244 0), (sB (k1 113) 1 u245 0), (sB (k1 113) 1 u246 0), (sB (k1 113) 1 u247 0), (sB (k1 113) 1 u248 0), (sB (k1 226) 1 u249 FF), (sB (k1 226) 1 u250 0), (sB (k1 226) 1 u251 0), (sB (k1 226) 1 u252 0), (sB (k1 226) 1 u253 0), (sB (k1 94) 1 (k1 111) FF), (sB (k1 94) 1 (k1 38) 0), (sB (k1 94) 1 (k1 224) 0), (sB (k1 94) 1 (k1 92) 0), (sB (k1 94) 1 (k1 57) 0), (sB (k1 94) 1 (k1 22) 0), (sB (k1 94) 1 (k1 164) 0), (sB (k1 94) 1 u251 0), (sB (k1 94) 1 u254 0), (sB (k1 94) 1 u255 0), (sB (k1 94) 1 u256 0), (sB (k1 94) 1 u257 0), (sB (k1 94) 1 u258 0), (sB (k1 94) 1 u259 0), (sB (k1 24) 1 u260 FF), (sB (k1 24) 1 u261 0), (sB (k1 24) 1 u262 0), (sB (k1 24) 1 u263 0), (sB (k1 41) 1 (k1 38) FF), (sB (k1 41) 1 u264 0), (sB (k1 41) 1 u265 0), (sB (k1 41) 1 u266 0), (sB (k1 41) 1 u267 0), (sB (k1 41) 1 u268 0), (sB (k1 41) 1 u269 0), (sB (k1 41) 1 u270 0), (sB (k1 57) 1 (k1 224) FF), (sB (k1 57) 1 (k1 92) 0), (sB (k1 57) 1 (k1 94) 0), (sB (k1 57) 1 (k1 164) 0), (sB (k1 57) 1 u249 0), (sB (k1 57) 1 u271 0), (sB (k1 57) 1 u272 0), (sB (k1 57) 1 u273 0), (sB (k1 57) 1 0x10000000010 0), (sB (k1 57) 1 u274 0), (sB (k1 57) 1 u275 0), (sB (k1 164) 1 (k1 94) FF), (sB (k1 164) 1 (k1 92) 0), (sB (k1 164) 1 (k1 224) 0), (sB (k1 164) 1 (k1 57) 0), (sB (k1 164) 1 0x20000400000 0), (sB (k1 164) 1 u276 0), (sB (k1 164) 1 u277 0), (sB (k1 164) 1 u278 0), (sB (k1 164) 1 u279 0), (sB (k1 111) 0 (k1 38) FF), (sB (k1 111) 0 u280 0), (sB (k1 111) 0 u281 0), (sB (k1 111) 0 u282 0), (sB (k1 111) 0 u283 0), (sB (k1 111) 0 u284 0), (sB (k1 111) 0 u285 0), (sB (k1 111) 1 (k1 38) FF), (sB (k1 111) 1 (k1 94) 0), (sB (k1 111) 1 (k1 224) 0), (sB (k1 111) 1 u286 0), (sB (k1 111) 1 u287 0), (sB (k1 111) 1 u288 0), (sB (k1 111) 1 0x8000100000800 0), (sB (k1 111) 1 u289 0), (sB (k1 111) 1 u290 0), (sB (k1 38) 0 (k1 94) FF), (sB (k1 38) 0 u291 0), (sB (k1 38) 0 u292 0), (sB (k1 38) 0 u293 0), (sB (k1 38) 1 (k1 111) FF), (sB (k1 38) 1 u294 0), (sB (k1 38) 1 u295 0), (sB (k1 38) 1 u296 0), (sB (k1 38) 1 u297 0), (sB (k1 38) 1 u298 0), (sB (k1 38) 1 0x200010001080000 0), (sB (k1 207) 1 (k1 111) FF), (sB (k1 207) 1 u299 0), (sB (k1 207) 1 u300 0), (sB (k1 207) 1 u301 0), (sB (k1 207) 1 u302 0), (sB (k1 207) 1 u303 0), (sB (k1 224) 0 u304 FF), (sB (k1 224) 0 u305 0), (sB (k1 224) 1 (k1 92) FF), (sB (k1 224) 1 (k1 94) 0), (sB (k1 224) 1 (k1 57) 0), (sB (k1 224) 1 (k1 164) 0), (sB (k1 224) 1 (k1 22) 0), (sB (k1 224) 1 (k1 111) 0), (sB (k1 224) 1 (k1 75) 0), (sB (k1 224) 1 u306 0), (sB (k1 224) 1 u307 0), (sB (k1 224) 1 u308 0), (sB (k1 224) 1 u309 0), (sB (k1 224) 1 u310 0), (sB (k1 224) 1 (k1 84) 0), (sB (k1 224) 1 (k1 48) 0), (sB (k1 224) 1 (k1 27) 0), (sB (k1 224) 1 u311 0), (sB (k1 75) 1 (k1 111) FF), (sB (k1 75) 1 u312 0), (sB (k1 75) 1 u286 0), (sB (k1 75) 1 0x200024000000000 0), (sB (k1 75) 1 u313 0), (sB (k1 75) 1 u314 0), (sB (k1 92) 1 (k1 224) FF), (sB (k1 92) 1 (k1 94) 0), (sB (k1 92) 1 (k1 111) 0), (sB (k1 92) 1 (k1 164) 0), (sB (k1 92) 1 (k1 57) 0), (sB (k1 92) 1 (k1 22) 0), (sB (k1 92) 1 (k1 207) 0), (sB (k1 92) 1 u315 0), (sB (k1 92) 1 u316 0), (sB (k1 92) 1 u317 0), (sB (k1 92) 1 (k1 102) 0), (sB (k1 92) 1 (k1 86) 0), (sB (k1 92) 1 (k1 76) 0), (sB (k1 92) 1 (k1 40) 0), (sB (k1 92) 1 (k1 19) 0), (sB (k1 92) 1 u318 0), (sB (k1 92) 1 u319 0), (sB (k1 22) 1 (k1 92) FF), (sB (k1 22) 1 (k1 94) 0), (sB (k1 22) 1 (k1 224) 0), (sB (k1 22) 1 (k1 38) 0), (sB (k1 22) 1 u320 0), (sB (k1 22) 1 u321 0), (sB (k1 22) 1 u322 0), (sB (k1 22) 1 u323 0), (sB (k1 22) 1 u324 0), ⟨u325, 2, FF, FF, FF, FF, 1⟩, (sF u326 0), (sF u264 0)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_f_0 : mFull2 Lz_0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma z_e_0 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] rtR 0 16 0 p = false := by
  refine ⟨Lz_0, z_f_0, fun p hp => ?_⟩
  simp only [Lz_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [z_0_0, z_0_1, z_0_2, z_0_3, z_0_4, z_0_5, z_0_6, z_0_7, z_0_8, z_0_9, z_0_10, z_0_11, z_0_12, z_0_13, z_0_14, z_0_15, z_0_16, z_0_17, z_0_18, z_0_19, z_0_20, z_0_21, z_0_22, z_0_23, z_0_24, z_0_25, z_0_26, z_0_27, z_0_28, z_0_29, z_0_30, z_0_31, z_0_32, z_0_33, z_0_34, z_0_35, z_0_36, z_0_37, z_0_38, z_0_39, z_0_40, z_0_41, z_0_42, z_0_43, z_0_44, z_0_45, z_0_46, z_0_47, z_0_48, z_0_49, z_0_50, z_0_51, z_0_52, z_0_53, z_0_54, z_0_55, z_0_56, z_0_57, z_0_58, z_0_59, z_0_60, z_0_61, z_0_62, z_0_63, z_0_64, z_0_65, z_0_66, z_0_67, z_0_68, z_0_69, z_0_70, z_0_71, z_0_72, z_0_73, z_0_74, z_0_75, z_0_76, z_0_77, z_0_78, z_0_79, z_0_80, z_0_81, z_0_82, z_0_83, z_0_84, z_0_85, z_0_86, z_0_87, z_0_88, z_0_89, z_0_90, z_0_91, z_0_92, z_0_93, z_0_94, z_0_95, z_0_96, z_0_97, z_0_98, z_0_99, z_0_100, z_0_101, z_0_102, z_0_103, z_0_104, z_0_105, z_0_106, z_0_107, z_0_108, z_0_109, z_0_110, z_0_111, z_0_112, z_0_113, z_0_114, z_0_115, z_0_116, z_0_117, z_0_118, z_0_119, z_0_120, z_0_121, z_0_122, z_0_123, z_0_124, z_0_125, z_0_126, z_0_127, z_0_128, z_0_129, z_0_130, z_0_131, z_0_132, z_0_133, z_0_134, z_0_135, z_0_136, z_0_137, z_0_138, z_0_139, z_0_140, z_0_141, z_0_142]
set_option maxHeartbeats 0 in lemma z_1_0 : Cz 1 (sB (k1 113) 1 u327 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_1 : Cz 1 (sB (k1 113) 1 u328 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_2 : Cz 1 (sB (k1 113) 1 u329 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_3 : Cz 1 (sB (k1 113) 1 0x40000200020080 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_4 : Cz 1 (sB (k1 113) 1 u330 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_5 : Cz 1 (sB (k1 113) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_6 : Cz 1 (sB (k1 226) 1 u331 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_7 : Cz 1 (sB (k1 226) 1 u332 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_8 : Cz 1 (sB (k1 226) 1 u333 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_9 : Cz 1 (sB (k1 226) 1 u334 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_10 : Cz 1 (sB (k1 226) 1 u335 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_11 : Cz 1 (sB (k1 226) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_12 : Cz 1 (sB (k1 94) 1 (k1 111) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_13 : Cz 1 (sB (k1 94) 1 (k1 224) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_14 : Cz 1 (sB (k1 94) 1 (k1 22) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_15 : Cz 1 (sB (k1 94) 1 (k1 38) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_16 : Cz 1 (sB (k1 94) 1 (k1 57) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_17 : Cz 1 (sB (k1 94) 1 (k1 92) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_18 : Cz 1 (sB (k1 94) 1 u336 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_19 : Cz 1 (sB (k1 94) 1 u337 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_20 : Cz 1 (sB (k1 94) 1 u338 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_21 : Cz 1 (sB (k1 94) 1 u339 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_22 : Cz 1 (sB (k1 94) 1 u340 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_23 : Cz 1 (sB (k1 94) 1 u341 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_24 : Cz 1 (sB (k1 94) 1 u342 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_25 : Cz 1 (sB (k1 94) 1 0 u343) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_26 : Cz 1 (sB (k1 94) 1 0 u344) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_27 : Cz 1 (sB (k1 24) 1 u345 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_28 : Cz 1 (sB (k1 24) 1 u346 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_29 : Cz 1 (sB (k1 24) 1 u347 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_30 : Cz 1 (sB (k1 24) 1 u348 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_31 : Cz 1 (sB (k1 41) 1 0x4000400000 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_32 : Cz 1 (sB (k1 41) 1 u349 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_33 : Cz 1 (sB (k1 41) 1 u350 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_34 : Cz 1 (sB (k1 41) 1 u351 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_35 : Cz 1 (sB (k1 41) 1 u352 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_36 : Cz 1 (sB (k1 41) 1 u353 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_37 : Cz 1 (sB (k1 41) 1 u354 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_38 : Cz 1 (sB (k1 41) 1 u355 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_39 : Cz 1 (sB (k1 41) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_40 : Cz 1 (sB (k1 57) 1 (k1 224) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_41 : Cz 1 (sB (k1 57) 1 (k1 94) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_42 : Cz 1 (sB (k1 57) 1 u356 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_43 : Cz 1 (sB (k1 57) 1 u357 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_44 : Cz 1 (sB (k1 57) 1 u271 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_45 : Cz 1 (sB (k1 57) 1 u272 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_46 : Cz 1 (sB (k1 57) 1 u273 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_47 : Cz 1 (sB (k1 57) 1 0x10000000010 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_48 : Cz 1 (sB (k1 57) 1 u358 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_49 : Cz 1 (sB (k1 57) 1 u359 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_50 : Cz 1 (sB (k1 57) 1 0 u360) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_51 : Cz 1 (sB (k1 57) 1 0 u361) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_52 : Cz 1 (sB (k1 164) 1 (k1 92) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_53 : Cz 1 (sB (k1 164) 1 (k1 94) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_54 : Cz 1 (sB (k1 164) 1 (k1 224) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_55 : Cz 1 (sB (k1 164) 1 u362 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_56 : Cz 1 (sB (k1 164) 1 0x20001400000 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_57 : Cz 1 (sB (k1 164) 1 u363 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_58 : Cz 1 (sB (k1 164) 1 u364 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_59 : Cz 1 (sB (k1 164) 1 u365 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_60 : Cz 1 (sB (k1 164) 1 u366 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_61 : Cz 1 (sB (k1 164) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_62 : Cz 1 (sB (k1 111) 0 (k1 38) FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_63 : Cz 1 (sB (k1 111) 0 (k1 111) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_64 : Cz 1 (sB (k1 111) 0 u300 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_65 : Cz 1 (sB (k1 111) 0 u286 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_66 : Cz 1 (sB (k1 111) 0 u367 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_67 : Cz 1 (sB (k1 111) 0 u368 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_68 : Cz 1 (sB (k1 111) 0 u369 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_69 : Cz 1 (sB (k1 111) 1 (k1 38) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_70 : Cz 1 (sB (k1 111) 1 (k1 94) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_71 : Cz 1 (sB (k1 111) 1 (k1 111) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_72 : Cz 1 (sB (k1 111) 1 u370 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_73 : Cz 1 (sB (k1 111) 1 u371 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_74 : Cz 1 (sB (k1 111) 1 u372 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_75 : Cz 1 (sB (k1 111) 1 u288 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_76 : Cz 1 (sB (k1 111) 1 0x8000100000800 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_77 : Cz 1 (sB (k1 111) 1 u373 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_78 : Cz 1 (sB (k1 111) 1 0 u374) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_79 : Cz 1 (sB (k1 111) 1 0 u375) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_80 : Cz 1 (sB (k1 38) 0 (k1 111) FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_81 : Cz 1 (sB (k1 38) 0 u376 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_82 : Cz 1 (sB (k1 38) 0 u251 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_83 : Cz 1 (sB (k1 38) 0 u377 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_84 : Cz 1 (sB (k1 38) 0 u378 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_85 : Cz 1 (sB (k1 38) 1 (k1 111) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_86 : Cz 1 (sB (k1 38) 1 0x4000400000 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_87 : Cz 1 (sB (k1 38) 1 u379 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_88 : Cz 1 (sB (k1 38) 1 u380 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_89 : Cz 1 (sB (k1 38) 1 u381 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_90 : Cz 1 (sB (k1 38) 1 u382 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_91 : Cz 1 (sB (k1 38) 1 u383 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_92 : Cz 1 (sB (k1 38) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_93 : Cz 1 (sB (k1 207) 1 u384 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_94 : Cz 1 (sB (k1 207) 1 u385 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_95 : Cz 1 (sB (k1 207) 1 u386 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_96 : Cz 1 (sB (k1 207) 1 u387 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_97 : Cz 1 (sB (k1 207) 1 u388 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_98 : Cz 1 (sB (k1 207) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_99 : Cz 1 (sB (k1 224) 0 u389 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_100 : Cz 1 (sB (k1 224) 0 u390 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_101 : Cz 1 (sB (k1 224) 1 (k1 92) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_102 : Cz 1 (sB (k1 224) 1 (k1 57) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_103 : Cz 1 (sB (k1 224) 1 (k1 94) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_104 : Cz 1 (sB (k1 224) 1 (k1 164) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_105 : Cz 1 (sB (k1 224) 1 (k1 111) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_106 : Cz 1 (sB (k1 224) 1 (k1 22) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_107 : Cz 1 (sB (k1 224) 1 u391 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_108 : Cz 1 (sB (k1 224) 1 u392 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_109 : Cz 1 (sB (k1 224) 1 u393 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_110 : Cz 1 (sB (k1 224) 1 u394 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_111 : Cz 1 (sB (k1 224) 1 u395 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_112 : Cz 1 (sB (k1 224) 1 u396 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_113 : Cz 1 (sB (k1 224) 1 0x1004000000000 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_114 : Cz 1 (sB (k1 224) 1 u397 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_115 : Cz 1 (sB (k1 224) 1 0 u343) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_116 : Cz 1 (sB (k1 224) 1 0 u344) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_117 : Cz 1 (sB (k1 75) 1 (k1 111) FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_118 : Cz 1 (sB (k1 75) 1 u398 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_119 : Cz 1 (sB (k1 75) 1 u399 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_120 : Cz 1 (sB (k1 75) 1 u400 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_121 : Cz 1 (sB (k1 75) 1 u401 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_122 : Cz 1 (sB (k1 92) 0 u402 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_123 : Cz 1 (sB (k1 92) 0 u403 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_124 : Cz 1 (sB (k1 92) 1 (k1 224) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_125 : Cz 1 (sB (k1 92) 1 (k1 164) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_126 : Cz 1 (sB (k1 92) 1 (k1 111) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_127 : Cz 1 (sB (k1 92) 1 (k1 94) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_128 : Cz 1 (sB (k1 92) 1 (k1 57) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_129 : Cz 1 (sB (k1 92) 1 u404 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_130 : Cz 1 (sB (k1 92) 1 u405 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_131 : Cz 1 (sB (k1 92) 1 u406 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_132 : Cz 1 (sB (k1 92) 1 u407 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_133 : Cz 1 (sB (k1 92) 1 u408 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_134 : Cz 1 (sB (k1 92) 1 u409 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_135 : Cz 1 (sB (k1 92) 1 u410 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_136 : Cz 1 (sB (k1 92) 1 0x10001000000 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_137 : Cz 1 (sB (k1 92) 1 0x4000080000 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_138 : Cz 1 (sB (k1 92) 1 0 u343) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_139 : Cz 1 (sB (k1 92) 1 0 u344) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_140 : Cz 1 (sB (k1 22) 1 (k1 94) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_141 : Cz 1 (sB (k1 22) 1 u411 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_142 : Cz 1 (sB (k1 22) 1 u412 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_143 : Cz 1 (sB (k1 22) 1 u345 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_144 : Cz 1 (sB (k1 22) 1 u264 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_145 : Cz 1 (sB (k1 22) 1 u413 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_146 : Cz 1 (sB (k1 22) 1 u414 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_147 : Cz 1 (sB (k1 22) 1 u415 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_148 : Cz 1 (sB (k1 22) 1 0 FF) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_149 : Cz 1 (sF u325 2) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_150 : Cz 1 (sF (k1 164) 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_151 : Cz 1 (sF u416 0) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_152 : Cz 1 (sN u417 FF 1) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_153 : Cz 1 (sN u418 FF 1) := g0 1 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_1_154 : Cz 1 (sN u419 FF 1) := g0 1 _ (by decide +kernel)
def Lz_1 : List Sh := [(sB (k1 113) 1 u327 0), (sB (k1 113) 1 u328 0), (sB (k1 113) 1 u329 0), (sB (k1 113) 1 0x40000200020080 0), (sB (k1 113) 1 u330 0), (sB (k1 113) 1 0 FF), (sB (k1 226) 1 u331 0), (sB (k1 226) 1 u332 0), (sB (k1 226) 1 u333 0), (sB (k1 226) 1 u334 0), (sB (k1 226) 1 u335 0), (sB (k1 226) 1 0 FF), (sB (k1 94) 1 (k1 111) 0), (sB (k1 94) 1 (k1 224) 0), (sB (k1 94) 1 (k1 22) 0), (sB (k1 94) 1 (k1 38) 0), (sB (k1 94) 1 (k1 57) 0), (sB (k1 94) 1 (k1 92) 0), (sB (k1 94) 1 u336 0), (sB (k1 94) 1 u337 0), (sB (k1 94) 1 u338 0), (sB (k1 94) 1 u339 0), (sB (k1 94) 1 u340 0), (sB (k1 94) 1 u341 0), (sB (k1 94) 1 u342 0), (sB (k1 94) 1 0 u343), (sB (k1 94) 1 0 u344), (sB (k1 24) 1 u345 FF), (sB (k1 24) 1 u346 0), (sB (k1 24) 1 u347 0), (sB (k1 24) 1 u348 0), (sB (k1 41) 1 0x4000400000 0), (sB (k1 41) 1 u349 0), (sB (k1 41) 1 u350 0), (sB (k1 41) 1 u351 0), (sB (k1 41) 1 u352 0), (sB (k1 41) 1 u353 0), (sB (k1 41) 1 u354 0), (sB (k1 41) 1 u355 0), (sB (k1 41) 1 0 FF), (sB (k1 57) 1 (k1 224) 0), (sB (k1 57) 1 (k1 94) 0), (sB (k1 57) 1 u356 0), (sB (k1 57) 1 u357 0), (sB (k1 57) 1 u271 0), (sB (k1 57) 1 u272 0), (sB (k1 57) 1 u273 0), (sB (k1 57) 1 0x10000000010 0), (sB (k1 57) 1 u358 0), (sB (k1 57) 1 u359 0), (sB (k1 57) 1 0 u360), (sB (k1 57) 1 0 u361), (sB (k1 164) 1 (k1 92) 0), (sB (k1 164) 1 (k1 94) 0), (sB (k1 164) 1 (k1 224) 0), (sB (k1 164) 1 u362 0), (sB (k1 164) 1 0x20001400000 0), (sB (k1 164) 1 u363 0), (sB (k1 164) 1 u364 0), (sB (k1 164) 1 u365 0), (sB (k1 164) 1 u366 0), (sB (k1 164) 1 0 FF), (sB (k1 111) 0 (k1 38) FF), (sB (k1 111) 0 (k1 111) 0), (sB (k1 111) 0 u300 0), (sB (k1 111) 0 u286 0), (sB (k1 111) 0 u367 0), (sB (k1 111) 0 u368 0), (sB (k1 111) 0 u369 0), (sB (k1 111) 1 (k1 38) 0), (sB (k1 111) 1 (k1 94) 0), (sB (k1 111) 1 (k1 111) 0), (sB (k1 111) 1 u370 0), (sB (k1 111) 1 u371 0), (sB (k1 111) 1 u372 0), (sB (k1 111) 1 u288 0), (sB (k1 111) 1 0x8000100000800 0), (sB (k1 111) 1 u373 0), (sB (k1 111) 1 0 u374), (sB (k1 111) 1 0 u375), (sB (k1 38) 0 (k1 111) FF), (sB (k1 38) 0 u376 0), (sB (k1 38) 0 u251 0), (sB (k1 38) 0 u377 0), (sB (k1 38) 0 u378 0), (sB (k1 38) 1 (k1 111) 0), (sB (k1 38) 1 0x4000400000 0), (sB (k1 38) 1 u379 0), (sB (k1 38) 1 u380 0), (sB (k1 38) 1 u381 0), (sB (k1 38) 1 u382 0), (sB (k1 38) 1 u383 0), (sB (k1 38) 1 0 FF), (sB (k1 207) 1 u384 0), (sB (k1 207) 1 u385 0), (sB (k1 207) 1 u386 0), (sB (k1 207) 1 u387 0), (sB (k1 207) 1 u388 0), (sB (k1 207) 1 0 FF), (sB (k1 224) 0 u389 FF), (sB (k1 224) 0 u390 0), (sB (k1 224) 1 (k1 92) 0), (sB (k1 224) 1 (k1 57) 0), (sB (k1 224) 1 (k1 94) 0), (sB (k1 224) 1 (k1 164) 0), (sB (k1 224) 1 (k1 111) 0), (sB (k1 224) 1 (k1 22) 0), (sB (k1 224) 1 u391 0), (sB (k1 224) 1 u392 0), (sB (k1 224) 1 u393 0), (sB (k1 224) 1 u394 0), (sB (k1 224) 1 u395 0), (sB (k1 224) 1 u396 0), (sB (k1 224) 1 0x1004000000000 0), (sB (k1 224) 1 u397 0), (sB (k1 224) 1 0 u343), (sB (k1 224) 1 0 u344), (sB (k1 75) 1 (k1 111) FF), (sB (k1 75) 1 u398 0), (sB (k1 75) 1 u399 0), (sB (k1 75) 1 u400 0), (sB (k1 75) 1 u401 0), (sB (k1 92) 0 u402 FF), (sB (k1 92) 0 u403 0), (sB (k1 92) 1 (k1 224) 0), (sB (k1 92) 1 (k1 164) 0), (sB (k1 92) 1 (k1 111) 0), (sB (k1 92) 1 (k1 94) 0), (sB (k1 92) 1 (k1 57) 0), (sB (k1 92) 1 u404 0), (sB (k1 92) 1 u405 0), (sB (k1 92) 1 u406 0), (sB (k1 92) 1 u407 0), (sB (k1 92) 1 u408 0), (sB (k1 92) 1 u409 0), (sB (k1 92) 1 u410 0), (sB (k1 92) 1 0x10001000000 0), (sB (k1 92) 1 0x4000080000 0), (sB (k1 92) 1 0 u343), (sB (k1 92) 1 0 u344), (sB (k1 22) 1 (k1 94) 0), (sB (k1 22) 1 u411 0), (sB (k1 22) 1 u412 0), (sB (k1 22) 1 u345 0), (sB (k1 22) 1 u264 0), (sB (k1 22) 1 u413 0), (sB (k1 22) 1 u414 0), (sB (k1 22) 1 u415 0), (sB (k1 22) 1 0 FF), (sF u325 2), (sF (k1 164) 0), (sF u416 0), (sN u417 FF 1), (sN u418 FF 1), (sN u419 FF 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_f_1 : mFull2 Lz_1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma z_e_1 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] rtR 0 16 1 p = false := by
  refine ⟨Lz_1, z_f_1, fun p hp => ?_⟩
  simp only [Lz_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [z_1_0, z_1_1, z_1_2, z_1_3, z_1_4, z_1_5, z_1_6, z_1_7, z_1_8, z_1_9, z_1_10, z_1_11, z_1_12, z_1_13, z_1_14, z_1_15, z_1_16, z_1_17, z_1_18, z_1_19, z_1_20, z_1_21, z_1_22, z_1_23, z_1_24, z_1_25, z_1_26, z_1_27, z_1_28, z_1_29, z_1_30, z_1_31, z_1_32, z_1_33, z_1_34, z_1_35, z_1_36, z_1_37, z_1_38, z_1_39, z_1_40, z_1_41, z_1_42, z_1_43, z_1_44, z_1_45, z_1_46, z_1_47, z_1_48, z_1_49, z_1_50, z_1_51, z_1_52, z_1_53, z_1_54, z_1_55, z_1_56, z_1_57, z_1_58, z_1_59, z_1_60, z_1_61, z_1_62, z_1_63, z_1_64, z_1_65, z_1_66, z_1_67, z_1_68, z_1_69, z_1_70, z_1_71, z_1_72, z_1_73, z_1_74, z_1_75, z_1_76, z_1_77, z_1_78, z_1_79, z_1_80, z_1_81, z_1_82, z_1_83, z_1_84, z_1_85, z_1_86, z_1_87, z_1_88, z_1_89, z_1_90, z_1_91, z_1_92, z_1_93, z_1_94, z_1_95, z_1_96, z_1_97, z_1_98, z_1_99, z_1_100, z_1_101, z_1_102, z_1_103, z_1_104, z_1_105, z_1_106, z_1_107, z_1_108, z_1_109, z_1_110, z_1_111, z_1_112, z_1_113, z_1_114, z_1_115, z_1_116, z_1_117, z_1_118, z_1_119, z_1_120, z_1_121, z_1_122, z_1_123, z_1_124, z_1_125, z_1_126, z_1_127, z_1_128, z_1_129, z_1_130, z_1_131, z_1_132, z_1_133, z_1_134, z_1_135, z_1_136, z_1_137, z_1_138, z_1_139, z_1_140, z_1_141, z_1_142, z_1_143, z_1_144, z_1_145, z_1_146, z_1_147, z_1_148, z_1_149, z_1_150, z_1_151, z_1_152, z_1_153, z_1_154]
set_option maxHeartbeats 0 in lemma z_2_0 : Cz 2 (sB (k1 113) 1 u420 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_1 : Cz 2 (sB (k1 113) 1 u421 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_2 : Cz 2 (sB (k1 113) 1 u422 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_3 : Cz 2 (sB (k1 113) 1 u423 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_4 : Cz 2 (sB (k1 113) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_5 : Cz 2 (sB (k1 226) 1 u424 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_6 : Cz 2 (sB (k1 226) 1 u425 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_7 : Cz 2 (sB (k1 226) 1 u426 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_8 : Cz 2 (sB (k1 226) 1 u427 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_9 : Cz 2 (sB (k1 226) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_10 : Cz 2 (sB (k1 94) 1 (k1 111) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_11 : Cz 2 (sB (k1 94) 1 u428 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_12 : Cz 2 (sB (k1 94) 1 u264 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_13 : Cz 2 (sB (k1 94) 1 u429 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_14 : Cz 2 (sB (k1 94) 1 u430 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_15 : Cz 2 (sB (k1 94) 1 u431 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_16 : Cz 2 (sB (k1 94) 1 u432 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_17 : Cz 2 (sB (k1 94) 1 u433 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_18 : Cz 2 (sB (k1 94) 1 u434 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_19 : Cz 2 (sB (k1 94) 1 u435 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_20 : Cz 2 (sB (k1 94) 1 0 u436) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_21 : Cz 2 (sB (k1 94) 1 0 u437) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_22 : Cz 2 (sB (k1 24) 1 u438 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_23 : Cz 2 (sB (k1 24) 1 u439 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_24 : Cz 2 (sB (k1 24) 1 u440 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_25 : Cz 2 (sB (k1 24) 1 u441 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_26 : Cz 2 (sB (k1 24) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_27 : Cz 2 (sB (k1 41) 1 u442 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_28 : Cz 2 (sB (k1 41) 1 u353 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_29 : Cz 2 (sB (k1 41) 1 u354 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_30 : Cz 2 (sB (k1 41) 1 u443 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_31 : Cz 2 (sB (k1 41) 1 u444 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_32 : Cz 2 (sB (k1 41) 1 u445 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_33 : Cz 2 (sB (k1 41) 1 0 u446) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_34 : Cz 2 (sB (k1 41) 1 0 u447) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_35 : Cz 2 (sB (k1 57) 0 u448 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_36 : Cz 2 (sB (k1 57) 0 u449 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_37 : Cz 2 (sB (k1 57) 1 u450 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_38 : Cz 2 (sB (k1 57) 1 u451 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_39 : Cz 2 (sB (k1 57) 1 u452 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_40 : Cz 2 (sB (k1 57) 1 u453 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_41 : Cz 2 (sB (k1 57) 1 u454 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_42 : Cz 2 (sB (k1 57) 1 u455 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_43 : Cz 2 (sB (k1 57) 1 u456 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_44 : Cz 2 (sB (k1 57) 1 u457 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_45 : Cz 2 (sB (k1 57) 1 0 u458) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_46 : Cz 2 (sB (k1 57) 1 0 u459) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_47 : Cz 2 (sB (k1 164) 0 u460 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_48 : Cz 2 (sB (k1 164) 0 u461 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_49 : Cz 2 (sB (k1 164) 1 u462 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_50 : Cz 2 (sB (k1 164) 1 u463 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_51 : Cz 2 (sB (k1 164) 1 u370 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_52 : Cz 2 (sB (k1 164) 1 u464 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_53 : Cz 2 (sB (k1 164) 1 u465 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_54 : Cz 2 (sB (k1 164) 1 u466 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_55 : Cz 2 (sB (k1 164) 1 u467 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_56 : Cz 2 (sB (k1 164) 1 0 u468) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_57 : Cz 2 (sB (k1 164) 1 0 u469) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_58 : Cz 2 (sB (k1 111) 0 (k1 111) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_59 : Cz 2 (sB (k1 111) 0 u470 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_60 : Cz 2 (sB (k1 111) 0 u471 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_61 : Cz 2 (sB (k1 111) 0 u472 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_62 : Cz 2 (sB (k1 111) 0 u473 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_63 : Cz 2 (sB (k1 111) 0 u474 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_64 : Cz 2 (sB (k1 111) 0 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_65 : Cz 2 (sB (k1 111) 1 (k1 111) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_66 : Cz 2 (sB (k1 111) 1 u430 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_67 : Cz 2 (sB (k1 111) 1 u475 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_68 : Cz 2 (sB (k1 111) 1 u476 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_69 : Cz 2 (sB (k1 111) 1 u477 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_70 : Cz 2 (sB (k1 111) 1 u478 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_71 : Cz 2 (sB (k1 111) 1 0x200000101000800 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_72 : Cz 2 (sB (k1 111) 1 u479 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_73 : Cz 2 (sB (k1 111) 1 0 u480) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_74 : Cz 2 (sB (k1 111) 1 0 u481) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_75 : Cz 2 (sB (k1 38) 0 (k1 38) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_76 : Cz 2 (sB (k1 38) 0 u249 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_77 : Cz 2 (sB (k1 38) 0 u482 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_78 : Cz 2 (sB (k1 38) 0 u483 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_79 : Cz 2 (sB (k1 38) 0 u484 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_80 : Cz 2 (sB (k1 38) 0 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_81 : Cz 2 (sB (k1 38) 1 (k1 38) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_82 : Cz 2 (sB (k1 38) 1 u485 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_83 : Cz 2 (sB (k1 38) 1 u486 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_84 : Cz 2 (sB (k1 38) 1 u487 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_85 : Cz 2 (sB (k1 38) 1 u488 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_86 : Cz 2 (sB (k1 38) 1 u489 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_87 : Cz 2 (sB (k1 38) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_88 : Cz 2 (sB (k1 207) 1 u490 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_89 : Cz 2 (sB (k1 207) 1 u491 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_90 : Cz 2 (sB (k1 207) 1 u492 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_91 : Cz 2 (sB (k1 207) 1 u493 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_92 : Cz 2 (sB (k1 207) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_93 : Cz 2 (sB (k1 224) 0 u494 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_94 : Cz 2 (sB (k1 224) 0 u495 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_95 : Cz 2 (sB (k1 224) 0 u496 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_96 : Cz 2 (sB (k1 224) 1 (k1 92) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_97 : Cz 2 (sB (k1 224) 1 u497 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_98 : Cz 2 (sB (k1 224) 1 u498 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_99 : Cz 2 (sB (k1 224) 1 u499 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_100 : Cz 2 (sB (k1 224) 1 u500 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_101 : Cz 2 (sB (k1 224) 1 u501 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_102 : Cz 2 (sB (k1 224) 1 u502 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_103 : Cz 2 (sB (k1 224) 1 u503 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_104 : Cz 2 (sB (k1 224) 1 u504 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_105 : Cz 2 (sB (k1 224) 1 u505 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_106 : Cz 2 (sB (k1 224) 1 0x24008000000 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_107 : Cz 2 (sB (k1 224) 1 0 u343) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_108 : Cz 2 (sB (k1 224) 1 0 u344) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_109 : Cz 2 (sB (k1 75) 1 u490 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_110 : Cz 2 (sB (k1 75) 1 u506 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_111 : Cz 2 (sB (k1 75) 1 0x200004100010040 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_112 : Cz 2 (sB (k1 75) 1 u507 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_113 : Cz 2 (sB (k1 75) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_114 : Cz 2 (sB (k1 92) 0 u508 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_115 : Cz 2 (sB (k1 92) 0 u509 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_116 : Cz 2 (sB (k1 92) 1 (k1 224) 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_117 : Cz 2 (sB (k1 92) 1 u510 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_118 : Cz 2 (sB (k1 92) 1 u511 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_119 : Cz 2 (sB (k1 92) 1 u512 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_120 : Cz 2 (sB (k1 92) 1 u513 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_121 : Cz 2 (sB (k1 92) 1 u514 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_122 : Cz 2 (sB (k1 92) 1 u515 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_123 : Cz 2 (sB (k1 92) 1 u516 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_124 : Cz 2 (sB (k1 92) 1 u517 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_125 : Cz 2 (sB (k1 92) 1 u518 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_126 : Cz 2 (sB (k1 92) 1 u519 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_127 : Cz 2 (sB (k1 92) 1 0 u343) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_128 : Cz 2 (sB (k1 92) 1 0 u344) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_129 : Cz 2 (sB (k1 22) 1 u283 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_130 : Cz 2 (sB (k1 22) 1 u327 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_131 : Cz 2 (sB (k1 22) 1 u520 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_132 : Cz 2 (sB (k1 22) 1 u521 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_133 : Cz 2 (sB (k1 22) 1 u522 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_134 : Cz 2 (sB (k1 22) 1 u523 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_135 : Cz 2 (sB (k1 22) 1 0 FF) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_136 : Cz 2 (sF u325 2) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_137 : Cz 2 (sF u524 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_138 : Cz 2 (sN (k1 141) FF 1) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_139 : Cz 2 (sN u419 FF 1) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_140 : Cz 2 (sN (k1 85) u525 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_141 : Cz 2 (sN (k1 85) u526 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_142 : Cz 2 (sN (k1 85) 0 1) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_143 : Cz 2 (sN (k1 139) u527 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_144 : Cz 2 (sN (k1 139) u528 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_145 : Cz 2 (sN (k1 139) u529 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_146 : Cz 2 (sN (k1 139) 0 1) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_147 : Cz 2 (sN (k1 192) u343 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_148 : Cz 2 (sN (k1 192) u344 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_149 : Cz 2 (sN (k1 192) 0 1) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_150 : Cz 2 (sN (k1 211) u525 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_151 : Cz 2 (sN (k1 211) u526 0) := g0 2 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_2_152 : Cz 2 (sN (k1 211) 0 1) := g0 2 _ (by decide +kernel)
def Lz_2 : List Sh := [(sB (k1 113) 1 u420 0), (sB (k1 113) 1 u421 0), (sB (k1 113) 1 u422 0), (sB (k1 113) 1 u423 0), (sB (k1 113) 1 0 FF), (sB (k1 226) 1 u424 0), (sB (k1 226) 1 u425 0), (sB (k1 226) 1 u426 0), (sB (k1 226) 1 u427 0), (sB (k1 226) 1 0 FF), (sB (k1 94) 1 (k1 111) 0), (sB (k1 94) 1 u428 0), (sB (k1 94) 1 u264 0), (sB (k1 94) 1 u429 0), (sB (k1 94) 1 u430 0), (sB (k1 94) 1 u431 0), (sB (k1 94) 1 u432 0), (sB (k1 94) 1 u433 0), (sB (k1 94) 1 u434 0), (sB (k1 94) 1 u435 0), (sB (k1 94) 1 0 u436), (sB (k1 94) 1 0 u437), (sB (k1 24) 1 u438 0), (sB (k1 24) 1 u439 0), (sB (k1 24) 1 u440 0), (sB (k1 24) 1 u441 0), (sB (k1 24) 1 0 FF), (sB (k1 41) 1 u442 0), (sB (k1 41) 1 u353 0), (sB (k1 41) 1 u354 0), (sB (k1 41) 1 u443 0), (sB (k1 41) 1 u444 0), (sB (k1 41) 1 u445 0), (sB (k1 41) 1 0 u446), (sB (k1 41) 1 0 u447), (sB (k1 57) 0 u448 FF), (sB (k1 57) 0 u449 0), (sB (k1 57) 1 u450 0), (sB (k1 57) 1 u451 0), (sB (k1 57) 1 u452 0), (sB (k1 57) 1 u453 0), (sB (k1 57) 1 u454 0), (sB (k1 57) 1 u455 0), (sB (k1 57) 1 u456 0), (sB (k1 57) 1 u457 0), (sB (k1 57) 1 0 u458), (sB (k1 57) 1 0 u459), (sB (k1 164) 0 u460 FF), (sB (k1 164) 0 u461 0), (sB (k1 164) 1 u462 0), (sB (k1 164) 1 u463 0), (sB (k1 164) 1 u370 0), (sB (k1 164) 1 u464 0), (sB (k1 164) 1 u465 0), (sB (k1 164) 1 u466 0), (sB (k1 164) 1 u467 0), (sB (k1 164) 1 0 u468), (sB (k1 164) 1 0 u469), (sB (k1 111) 0 (k1 111) 0), (sB (k1 111) 0 u470 0), (sB (k1 111) 0 u471 0), (sB (k1 111) 0 u472 0), (sB (k1 111) 0 u473 0), (sB (k1 111) 0 u474 0), (sB (k1 111) 0 0 FF), (sB (k1 111) 1 (k1 111) 0), (sB (k1 111) 1 u430 0), (sB (k1 111) 1 u475 0), (sB (k1 111) 1 u476 0), (sB (k1 111) 1 u477 0), (sB (k1 111) 1 u478 0), (sB (k1 111) 1 0x200000101000800 0), (sB (k1 111) 1 u479 0), (sB (k1 111) 1 0 u480), (sB (k1 111) 1 0 u481), (sB (k1 38) 0 (k1 38) 0), (sB (k1 38) 0 u249 0), (sB (k1 38) 0 u482 0), (sB (k1 38) 0 u483 0), (sB (k1 38) 0 u484 0), (sB (k1 38) 0 0 FF), (sB (k1 38) 1 (k1 38) 0), (sB (k1 38) 1 u485 0), (sB (k1 38) 1 u486 0), (sB (k1 38) 1 u487 0), (sB (k1 38) 1 u488 0), (sB (k1 38) 1 u489 0), (sB (k1 38) 1 0 FF), (sB (k1 207) 1 u490 0), (sB (k1 207) 1 u491 0), (sB (k1 207) 1 u492 0), (sB (k1 207) 1 u493 0), (sB (k1 207) 1 0 FF), (sB (k1 224) 0 u494 FF), (sB (k1 224) 0 u495 0), (sB (k1 224) 0 u496 0), (sB (k1 224) 1 (k1 92) 0), (sB (k1 224) 1 u497 0), (sB (k1 224) 1 u498 0), (sB (k1 224) 1 u499 0), (sB (k1 224) 1 u500 0), (sB (k1 224) 1 u501 0), (sB (k1 224) 1 u502 0), (sB (k1 224) 1 u503 0), (sB (k1 224) 1 u504 0), (sB (k1 224) 1 u505 0), (sB (k1 224) 1 0x24008000000 0), (sB (k1 224) 1 0 u343), (sB (k1 224) 1 0 u344), (sB (k1 75) 1 u490 0), (sB (k1 75) 1 u506 0), (sB (k1 75) 1 0x200004100010040 0), (sB (k1 75) 1 u507 0), (sB (k1 75) 1 0 FF), (sB (k1 92) 0 u508 FF), (sB (k1 92) 0 u509 0), (sB (k1 92) 1 (k1 224) 0), (sB (k1 92) 1 u510 0), (sB (k1 92) 1 u511 0), (sB (k1 92) 1 u512 0), (sB (k1 92) 1 u513 0), (sB (k1 92) 1 u514 0), (sB (k1 92) 1 u515 0), (sB (k1 92) 1 u516 0), (sB (k1 92) 1 u517 0), (sB (k1 92) 1 u518 0), (sB (k1 92) 1 u519 0), (sB (k1 92) 1 0 u343), (sB (k1 92) 1 0 u344), (sB (k1 22) 1 u283 0), (sB (k1 22) 1 u327 0), (sB (k1 22) 1 u520 0), (sB (k1 22) 1 u521 0), (sB (k1 22) 1 u522 0), (sB (k1 22) 1 u523 0), (sB (k1 22) 1 0 FF), (sF u325 2), (sF u524 0), (sN (k1 141) FF 1), (sN u419 FF 1), (sN (k1 85) u525 0), (sN (k1 85) u526 0), (sN (k1 85) 0 1), (sN (k1 139) u527 0), (sN (k1 139) u528 0), (sN (k1 139) u529 0), (sN (k1 139) 0 1), (sN (k1 192) u343 0), (sN (k1 192) u344 0), (sN (k1 192) 0 1), (sN (k1 211) u525 0), (sN (k1 211) u526 0), (sN (k1 211) 0 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_f_2 : mFull2 Lz_2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma z_e_2 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] rtR 0 16 2 p = false := by
  refine ⟨Lz_2, z_f_2, fun p hp => ?_⟩
  simp only [Lz_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [z_2_0, z_2_1, z_2_2, z_2_3, z_2_4, z_2_5, z_2_6, z_2_7, z_2_8, z_2_9, z_2_10, z_2_11, z_2_12, z_2_13, z_2_14, z_2_15, z_2_16, z_2_17, z_2_18, z_2_19, z_2_20, z_2_21, z_2_22, z_2_23, z_2_24, z_2_25, z_2_26, z_2_27, z_2_28, z_2_29, z_2_30, z_2_31, z_2_32, z_2_33, z_2_34, z_2_35, z_2_36, z_2_37, z_2_38, z_2_39, z_2_40, z_2_41, z_2_42, z_2_43, z_2_44, z_2_45, z_2_46, z_2_47, z_2_48, z_2_49, z_2_50, z_2_51, z_2_52, z_2_53, z_2_54, z_2_55, z_2_56, z_2_57, z_2_58, z_2_59, z_2_60, z_2_61, z_2_62, z_2_63, z_2_64, z_2_65, z_2_66, z_2_67, z_2_68, z_2_69, z_2_70, z_2_71, z_2_72, z_2_73, z_2_74, z_2_75, z_2_76, z_2_77, z_2_78, z_2_79, z_2_80, z_2_81, z_2_82, z_2_83, z_2_84, z_2_85, z_2_86, z_2_87, z_2_88, z_2_89, z_2_90, z_2_91, z_2_92, z_2_93, z_2_94, z_2_95, z_2_96, z_2_97, z_2_98, z_2_99, z_2_100, z_2_101, z_2_102, z_2_103, z_2_104, z_2_105, z_2_106, z_2_107, z_2_108, z_2_109, z_2_110, z_2_111, z_2_112, z_2_113, z_2_114, z_2_115, z_2_116, z_2_117, z_2_118, z_2_119, z_2_120, z_2_121, z_2_122, z_2_123, z_2_124, z_2_125, z_2_126, z_2_127, z_2_128, z_2_129, z_2_130, z_2_131, z_2_132, z_2_133, z_2_134, z_2_135, z_2_136, z_2_137, z_2_138, z_2_139, z_2_140, z_2_141, z_2_142, z_2_143, z_2_144, z_2_145, z_2_146, z_2_147, z_2_148, z_2_149, z_2_150, z_2_151, z_2_152]
set_option maxHeartbeats 0 in lemma z_3_0 : Cz 3 (sB (k1 94) 1 u530 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_1 : Cz 3 (sB (k1 94) 1 u531 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_2 : Cz 3 (sB (k1 94) 1 u532 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_3 : Cz 3 (sB (k1 94) 1 0 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_4 : Cz 3 (sB (k1 41) 1 u533 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_5 : Cz 3 (sB (k1 41) 1 u534 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_6 : Cz 3 (sB (k1 57) 1 u535 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_7 : Cz 3 (sB (k1 57) 1 u536 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_8 : Cz 3 (sB (k1 57) 1 0 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_9 : Cz 3 (sB (k1 164) 1 u537 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_10 : Cz 3 (sB (k1 164) 1 u538 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_11 : Cz 3 (sB (k1 164) 1 0 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_12 : Cz 3 (sB (k1 111) 0 u539 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_13 : Cz 3 (sB (k1 111) 0 u540 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_14 : Cz 3 (sB (k1 111) 1 u541 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_15 : Cz 3 (sB (k1 111) 1 u542 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_16 : Cz 3 (sB (k1 111) 1 0 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_17 : Cz 3 (sB (k1 38) 1 u543 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_18 : Cz 3 (sB (k1 38) 1 u544 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_19 : Cz 3 (sB (k1 224) 1 u545 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_20 : Cz 3 (sB (k1 224) 1 u546 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_21 : Cz 3 (sB (k1 224) 1 0 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_22 : Cz 3 (sB (k1 92) 1 u547 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_23 : Cz 3 (sB (k1 92) 1 u548 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_24 : Cz 3 (sB (k1 92) 1 0 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_25 : Cz 3 (sB (k1 22) 1 u549 FF) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_26 : Cz 3 (sB (k1 22) 1 u550 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_27 : Cz 3 (sF (k1 207) 2) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_28 : Cz 3 (sF (k1 75) 2) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_29 : Cz 3 (sF (k1 113) 2) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_30 : Cz 3 (sF (k1 226) 2) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_31 : Cz 3 (sF u551 2) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_32 : Cz 3 (sF (k1 38) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_33 : Cz 3 (sF (k1 224) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_34 : Cz 3 (sF u552 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_35 : Cz 3 (sF u553 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_36 : Cz 3 (sN u554 FF 1) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_37 : Cz 3 (sN (k1 85) u555 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_38 : Cz 3 (sN (k1 85) u556 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_39 : Cz 3 (sN (k1 85) u557 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_40 : Cz 3 (sN (k1 85) u558 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_41 : Cz 3 (sN (k1 85) 0 1) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_42 : Cz 3 (sN (k1 122) u559 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_43 : Cz 3 (sN (k1 122) u560 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_44 : Cz 3 (sN (k1 122) 0 1) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_45 : Cz 3 (sN (k1 139) u561 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_46 : Cz 3 (sN (k1 139) (k1 192) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_47 : Cz 3 (sN (k1 139) (k1 141) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_48 : Cz 3 (sN (k1 139) (k1 139) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_49 : Cz 3 (sN (k1 139) (k1 122) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_50 : Cz 3 (sN (k1 139) (k1 101) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_51 : Cz 3 (sN (k1 139) (k1 85) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_52 : Cz 3 (sN (k1 139) (k1 75) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_53 : Cz 3 (sN (k1 139) (k1 39) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_54 : Cz 3 (sN (k1 139) (k1 18) 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_55 : Cz 3 (sN (k1 139) 0 1) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_56 : Cz 3 (sN (k1 141) u559 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_57 : Cz 3 (sN (k1 141) u560 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_58 : Cz 3 (sN (k1 141) 0 1) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_59 : Cz 3 (sN (k1 192) u562 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_60 : Cz 3 (sN (k1 192) u563 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_61 : Cz 3 (sN (k1 192) u564 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_62 : Cz 3 (sN (k1 192) u565 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_63 : Cz 3 (sN (k1 192) 0x8000040000 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_64 : Cz 3 (sN (k1 192) 0 1) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_65 : Cz 3 (sN (k1 211) u562 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_66 : Cz 3 (sN (k1 211) u563 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_67 : Cz 3 (sN (k1 211) u564 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_68 : Cz 3 (sN (k1 211) u565 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_69 : Cz 3 (sN (k1 211) 0x8000040000 0) := g0 3 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_3_70 : Cz 3 (sN (k1 211) 0 1) := g0 3 _ (by decide +kernel)
def Lz_3 : List Sh := [(sB (k1 94) 1 u530 0), (sB (k1 94) 1 u531 0), (sB (k1 94) 1 u532 0), (sB (k1 94) 1 0 FF), (sB (k1 41) 1 u533 FF), (sB (k1 41) 1 u534 0), (sB (k1 57) 1 u535 0), (sB (k1 57) 1 u536 0), (sB (k1 57) 1 0 FF), (sB (k1 164) 1 u537 0), (sB (k1 164) 1 u538 0), (sB (k1 164) 1 0 FF), (sB (k1 111) 0 u539 FF), (sB (k1 111) 0 u540 0), (sB (k1 111) 1 u541 0), (sB (k1 111) 1 u542 0), (sB (k1 111) 1 0 FF), (sB (k1 38) 1 u543 FF), (sB (k1 38) 1 u544 0), (sB (k1 224) 1 u545 0), (sB (k1 224) 1 u546 0), (sB (k1 224) 1 0 FF), (sB (k1 92) 1 u547 0), (sB (k1 92) 1 u548 0), (sB (k1 92) 1 0 FF), (sB (k1 22) 1 u549 FF), (sB (k1 22) 1 u550 0), (sF (k1 207) 2), (sF (k1 75) 2), (sF (k1 113) 2), (sF (k1 226) 2), (sF u551 2), (sF (k1 38) 0), (sF (k1 224) 0), (sF u552 0), (sF u553 0), (sN u554 FF 1), (sN (k1 85) u555 0), (sN (k1 85) u556 0), (sN (k1 85) u557 0), (sN (k1 85) u558 0), (sN (k1 85) 0 1), (sN (k1 122) u559 0), (sN (k1 122) u560 0), (sN (k1 122) 0 1), (sN (k1 139) u561 0), (sN (k1 139) (k1 192) 0), (sN (k1 139) (k1 141) 0), (sN (k1 139) (k1 139) 0), (sN (k1 139) (k1 122) 0), (sN (k1 139) (k1 101) 0), (sN (k1 139) (k1 85) 0), (sN (k1 139) (k1 75) 0), (sN (k1 139) (k1 39) 0), (sN (k1 139) (k1 18) 0), (sN (k1 139) 0 1), (sN (k1 141) u559 0), (sN (k1 141) u560 0), (sN (k1 141) 0 1), (sN (k1 192) u562 0), (sN (k1 192) u563 0), (sN (k1 192) u564 0), (sN (k1 192) u565 0), (sN (k1 192) 0x8000040000 0), (sN (k1 192) 0 1), (sN (k1 211) u562 0), (sN (k1 211) u563 0), (sN (k1 211) u564 0), (sN (k1 211) u565 0), (sN (k1 211) 0x8000040000 0), (sN (k1 211) 0 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_f_3 : mFull2 Lz_3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma z_e_3 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] rtR 0 16 3 p = false := by
  refine ⟨Lz_3, z_f_3, fun p hp => ?_⟩
  simp only [Lz_3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [z_3_0, z_3_1, z_3_2, z_3_3, z_3_4, z_3_5, z_3_6, z_3_7, z_3_8, z_3_9, z_3_10, z_3_11, z_3_12, z_3_13, z_3_14, z_3_15, z_3_16, z_3_17, z_3_18, z_3_19, z_3_20, z_3_21, z_3_22, z_3_23, z_3_24, z_3_25, z_3_26, z_3_27, z_3_28, z_3_29, z_3_30, z_3_31, z_3_32, z_3_33, z_3_34, z_3_35, z_3_36, z_3_37, z_3_38, z_3_39, z_3_40, z_3_41, z_3_42, z_3_43, z_3_44, z_3_45, z_3_46, z_3_47, z_3_48, z_3_49, z_3_50, z_3_51, z_3_52, z_3_53, z_3_54, z_3_55, z_3_56, z_3_57, z_3_58, z_3_59, z_3_60, z_3_61, z_3_62, z_3_63, z_3_64, z_3_65, z_3_66, z_3_67, z_3_68, z_3_69, z_3_70]
set_option maxHeartbeats 0 in lemma z_4_0 : Cz 4 (sF FF 2) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_1 : Cz 4 (sN (k1 211) FF 1) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_2 : Cz 4 (sN u566 FF 1) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_3 : Cz 4 (sN (k1 85) FF 1) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_4 : Cz 4 (sN u567 FF 1) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_5 : Cz 4 (sN (k1 139) u568 0) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_6 : Cz 4 (sN (k1 139) u558 0) := g0 4 _ (by decide +kernel)
set_option maxHeartbeats 0 in lemma z_4_7 : Cz 4 (sN (k1 139) 0 1) := g0 4 _ (by decide +kernel)
def Lz_4 : List Sh := [(sF FF 2), (sN (k1 211) FF 1), (sN u566 FF 1), (sN (k1 85) FF 1), (sN u567 FF 1), (sN (k1 139) u568 0), (sN (k1 139) u558 0), (sN (k1 139) 0 1)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_f_4 : mFull2 Lz_4 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma z_e_4 : ∃ M : List Sh, mFull2 M = true ∧ ∀ p ∈ M, chk2 [] rtR 0 16 4 p = false := by
  refine ⟨Lz_4, z_f_4, fun p hp => ?_⟩
  simp only [Lz_4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [z_4_0, z_4_1, z_4_2, z_4_3, z_4_4, z_4_5, z_4_6, z_4_7]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in theorem z_hi_0 : okT2 [] rtR 0 17 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] = true := by rw [prep0_okT2_prep]; decide +kernel
lemma iroot : Imp [] 0 17 := imp_ts2 (Or.inl rfl) z_p z_q irR (fun t ht => by
  have hh_0 := z_hi_0
  simp only [okT2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hh_0
  obtain ⟨h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hh_0
  interval_cases t
  · exact z_e_0
  · exact z_e_1
  · exact z_e_2
  · exact z_e_3
  · exact z_e_4
  · exact one2 h5
  · exact one2 h6
  · exact one2 h7
  · exact one2 h8
  · exact one2 h9
  · exact one2 h10
  · exact one2 h11
  · exact one2 h12
  · exact one2 h13
  · exact one2 h14
  · exact one2 h15
  · exact one2 h16
)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 10 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 9) || (x 3 && x 5) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 9) || (x 5 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)
def EF : ℕ := (((((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) ||| (rawP.getD 0 0 &&& rawP.getD 2 0)) ||| (rawP.getD 1 0 &&& rawP.getD 6 0)) ||| (rawP.getD 2 0 &&& rawP.getD 9 0)) ||| (rawP.getD 3 0 &&& rawP.getD 5 0)) ||| (rawP.getD 3 0 &&& rawP.getD 7 0)) ||| (rawP.getD 4 0 &&& rawP.getD 5 0)) ||| (rawP.getD 4 0 &&& rawP.getD 9 0)) ||| (rawP.getD 5 0 &&& rawP.getD 9 0)) ||| (rawP.getD 6 0 &&& rawP.getD 7 0)) ||| (rawP.getD 6 0 &&& rawP.getD 8 0)) ||| (rawP.getD 7 0 &&& rawP.getD 8 0)) ||| (rawP.getD 8 0 &&& rawP.getD 9 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 10 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 10 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 10 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 10 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 10 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
theorem final : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 9) || (x 3 && x 5) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 9) || (x 5 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)) t → 17 ≤ t := by
  rintro t ⟨D, hD, hs, hf⟩
  by_contra hlt
  have hlt' : t < 17 := by omega
  exact iroot D.size (by omega) (bridge D hD hf)
end PEqualNP.Outside.L_meta_136366

theorem PEqualNP.Outside.L_meta_136366 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 9) || (x 3 && x 5) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 9) || (x 5 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)) t → 17 ≤ t :=
  PEqualNP.Outside.L_meta_136366.final
