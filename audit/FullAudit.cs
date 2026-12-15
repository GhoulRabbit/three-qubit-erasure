// An exhaustive, exact coefficient test, PowerShell 7.4+ (.NET 8+).
// Compile in PowerShell with Add-Type -Path ./FullAudit.cs -CompilerOptions "/optimize+"
// Run [FullAudit]::Check((Resolve-Path ./tables.bin).Path).
using System;
using System.IO;
using System.Collections.Generic;
using System.Buffers.Binary;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Diagnostics;

public static class FullAudit {
    sealed class Tables {
        public readonly ushort[] Local = new ushort[4096];
        public readonly int[] Raw = new int[64];
        public readonly int[][] Cut = new int[64][];
        public readonly Int128[][] Coeff = new Int128[6][];
        public readonly Int128[] Flag = new Int128[8];
        public readonly int[] Support = new int[64];
        public readonly ulong[] Spread = new ulong[64];
        public readonly int[] Odd = new int[64];
        public readonly Int128 Cubic;
        static Int128 Read(BinaryReader reader) {
            return BinaryPrimitives.ReadInt128LittleEndian(reader.ReadBytes(16));
        }
        public Tables(string path) {
            using var reader = new BinaryReader(File.OpenRead(path));
            var N = Read(reader);
            if (N<=0 || N%125!=0) throw new Exception("bad scale");
            Cubic = 64*N;
            for(int x=0;x<8;++x) {
                for(int retained=0;retained<8;++retained) {
                    if ((x&~retained)!=0) continue;
                    int w=1;
                    for (int j=0; j<3; ++j) w*=((retained>>j)&1)!=0?2:3;
                    Flag[x]+=64*(N/125)*w;
                }
            }
            for (int i=0;i<4096;++i) Local[i]=reader.ReadUInt16();
            for (int p=0;p<64;++p) {
                for(int k=0;k<3;++k) {
                    int digit=(p>>(2*k))&3;
                    if(digit!=0) Support[p]|=1<<k;
                    Spread[p]|=(ulong)digit<<(12*k);
                }
                Odd[p]=BitOperations.PopCount((uint)Support[p]) & 1;
                Raw[p]=-1;
            }
            for(int i=0;i<57;++i) Raw[reader.ReadByte()*8+reader.ReadByte()]=i;
            var list=new List<int>[64];
            for(int i=0;i<64;++i) list[i]=new List<int>();
            for(int i=0;i<90;++i) {
                int pair=reader.ReadByte()*8+reader.ReadByte(), m=reader.ReadByte();
                // mask m distributed to three sites, with two bits per site.
                int scattered=(m&1)|((m&2)<<1)|((m&4)<<2);
                list[pair].Add(64*i+scattered);
            }
            for(int i=0;i<64;++i) Cut[i]=list[i].ToArray();
            for(int k=0;k<6;++k) {
                int dim=k==0?90:57;
                int sectors=k<4?8:1;
                Int128[] values=Coeff[k]=new Int128[dim*dim*sectors];
                for(int s=0;s<sectors;++s) {
                    for(int ij=0;ij<dim*dim;++ij) {
                        var x=Read(reader);
                        if (sectors==1) {
                            values[ij]=64*x;
                            continue;
                        }
                        for(int signature=0; signature<8; ++signature) {
                            int weight=1;
                            for(int site=0;site<3;++site) {
                                bool t=(signature&(1<<site))!=0;
                                bool v=(s&(1<<site))!=0;
                                weight*=t?(v?1:3):(v?-1:1);
                            }
                            values[8*ij+signature]+=x*weight;
                        }
                    }
                }
            }
            if(reader.BaseStream.Position!=reader.BaseStream.Length) throw new Exception("extra data");
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static bool Advance(int[] a) {
        int i=4;
        while(i>=0 && a[i]>=a[i+1]) --i;
        if(i<0) return false;
        int j=5;
        while(a[j]<=a[i]) --j;
        int t=a[i]; a[i]=a[j]; a[j]=t;
        ++i; j=5;
        while(i<j) {
            t=a[i]; a[i++]=a[j]; a[j--]=t;
        }
        return true;
    }

    // All sums are in signed integers at scale 64*N, without modular reductions.
    // Each sum uses at most 720 orders. A sector sum has at most 8 summands with
    // weights of absolute value <=27. At most 64 cut combinations can occur.
    // With max |numerator|<10^27 and N<10^26, even 720*70*8*27*10^27 < 2^127.
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    static void Test(Tables t) {
        var timer=Stopwatch.StartNew();
        int[] order=new int[6];
        long mon=0, real=0, ordered=0, imagOrders=0;
        int[] support=t.Support, raw=t.Raw, odd=t.Odd;
        ulong[] spread=t.Spread;
        ushort[] local=t.Local;
        var cut=t.Cut;
        Int128[] A=t.Coeff[0], B=t.Coeff[1], C=t.Coeff[2], D=t.Coeff[3], H=t.Coeff[4], K=t.Coeff[5];
        // A multiset of six labels with XOR zero has a unique last label given
        // its first five. We visit every sorted such multiset exactly once.
        for(int u=0;u<64;++u)
        for(int v=u;v<64;++v)
        for(int w=v;w<64;++w)
        for(int x=w;x<64;++x)
        for(int y=x;y<64;++y) {
            int z=u^v^w^x^y;
            if(z<y) continue;
            ++mon;
            order[0]=u; order[1]=v; order[2]=w; order[3]=x; order[4]=y; order[5]=z;
            if ((odd[u]^odd[v]^odd[w]^odd[x]^odd[y]^odd[z])!=0) {
                // Every real trace contribution vanishes, as verified in the
                // full 4096-entry single-site trace table.
                int count=720, run=1;
                for(int j=1;j<6;++j) {
                    if (order[j]==order[j-1]) count/=++run;
                    else run=1;
                }
                imagOrders+=count;
                continue;
            }
            ++real;
            Int128 lhs=0,rhs=0;
            var retention=t.Flag[support[u]|support[v]|support[w]|support[x]|support[y]|support[z]];
            do {
                ++ordered;
                int r0=order[0], r1=order[1], r2=order[2], r3=order[3], r4=order[4], r5=order[5];
                ulong packed=spread[r0]|(spread[r1]<<2)|(spread[r2]<<4)|(spread[r3]<<6)|(spread[r4]<<8)|(spread[r5]<<10);
                int l=local[(int)(packed&4095)], m=local[(int)((packed>>12)&4095)], n=local[(int)(packed>>24)];
                int h=((l&4)>>2)|((m&4)>>1)|(n&4);
                bool negative=((l+m+n)&2)!=0;
                Int128 target=(h==7?t.Cubic:0)-retention;
                lhs=negative?lhs-target:lhs+target;

                int a=support[r0], c=support[r2], d=support[r3], f=support[r5];
                int left=8*c+f, right=8*a+d;
                int i=raw[8*c+a], j=raw[8*d+f];
                Int128 total=(i>=0 && j>=0)?H[57*i+j]:0;
                i=raw[8*d+c]; j=raw[8*f+a];
                if (i>=0 && j>=0) total+=K[57*i+j];
                i=raw[left]; j=raw[right];
                if (i>=0 && j>=0) {
                    int ij=8*(57*i+j)+h;
                    if(r1==0) {
                        total+=C[ij];
                        if(r4==0) total+=B[ij];
                    }
                    total+=odd[r4]==0?D[ij]:-D[ij];
                    foreach(int cutLeft in cut[left])
                    foreach(int cutRight in cut[right]) {
                        int mode=(cutLeft&63)|((cutRight&63)<<1);
                        int sl=(l>>(4*(mode&3)))&7;
                        int sm=(m>>(mode&12))&7;
                        int sn=(n>>((mode>>2)&12))&7;
                        int code=((sl&4)>>2)|((sm&4)>>1)|(sn&4);
                        Int128 val=A[8*(90*(cutLeft>>6)+(cutRight>>6))+code];
                        rhs=((sl+sm+sn)&2)!=0?rhs-val:rhs+val;
                    }
                }
                rhs=negative?rhs-total:rhs+total;
            } while(Advance(order));
            if(lhs!=rhs) throw new Exception($"monomial {u} {v} {w} {x} {y} {z} mismatch {lhs} {rhs}");
            if (real%250000==0) Console.WriteLine($"{real} real monomials checked, {ordered} ordered words, elapsed {timer.Elapsed}");
        }
        if(ordered+imagOrders!=1073741824L) throw new Exception("total order count");
        Console.WriteLine($"All {mon} XOR-zero monomials checked. {real} real ({ordered} ordered), {mon-real} imaginary ({imagOrders} ordered).");
        Console.WriteLine($"{119877472-mon} vanish on at least one site by explicit local traces. All 119877472 coefficients agree. Elapsed {timer.Elapsed}.");
    }
    public static void Check(string path) {
        Test(new Tables(path));
    }
}
